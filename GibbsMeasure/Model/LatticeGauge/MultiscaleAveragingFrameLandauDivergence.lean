/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLandauRoughDivergence
public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrame
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenDivergenceEndpoint
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGaugeLandau

/-!
# The projected rough divergence at uniformly averaging frame families

T. Bałaban, CMP 99 (1985), 389: `R(U)` the Landau projection (3.25), `P = I - R(U)` (p. 399). The
weighted bounds of `P D*` and of `G′ R D*` of `MultiscaleLandauRoughDivergence` are reductions to
the first and third entries of (3.42) for `G′` and to (3.48); this file discharges them on the whole
torus for the kernels of a uniformly averaging frame family.

* `exists_separation_le_of_rates_projected`: the arithmetic of the separation that the rate
  conditions need.
* `IsUniformAveragingFrame.exists_landau_conjTranspose_inputs`: the inputs of those reductions at
  the kernel of a uniformly averaging frame family, on the whole torus, with constants chosen
  first: the cells and entries of the kernel, the cell bound of `G′`
  (`exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette`), the entry decay of
  `(Q′ G′² Q′*)⁻¹` (`IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq`) and the
  rough-divergence cell bound
  (`exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell` at `cellWeight a`).
* `IsUniformAveragingFrame.exists_norm_one_sub_landau_conjTranspose_le_pow`: `P D* : X_{m+1} → Y_m`
  on the whole torus at every uniformly averaging frame family, with constants chosen before the
  torus, the depth, the domains, the contour choice, the field and the rate `0 ≤ λ ≤ λ₀`.
* `IsUniformAveragingFrame.exists_norm_landau_conjTranspose_le_pow`: `G′ R D* : X_{m+1} → Y_{m+2}`
  (`m = 0`: `X₁ → Y₂`) on the whole torus at every uniformly averaging frame family, with the
  same order of constants.
-/

@[expose] public section

open Finset Matrix SimpleGraph

namespace LatticeGauge.Multiscale

/-- **A separation for the rates of the projected rough divergence** (arithmetic of the rate
conditions of `norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_pow` and
`norm_extend_inv_multiscaleOperatorOn_landau_conjTranspose_le_pow`): for `L ≥ 1`, rates with
`0 < δ₄ ≤ β/2` and `δ₄ ≤ δ'/2`, `m ∈ ℕ` and four lower bounds there is `ϱ₀` above the four bounds
with `1 < ϱ₀`, `δ₄ ≤ β - d log L / (ϱ₀ - 1)`, `2 log L ≤ (δ' - δ₄/2)(ϱ₀ - 1)`,
`(m + 1) log L ≤ (δ₄/32)(ϱ₀ - 1)` and `2 d log L ≤ (δ₄/64)(ϱ₀ - 1)`. -/
theorem exists_separation_le_of_rates_projected (d : ℕ) {L : ℕ} (hL : 1 ≤ L) {β δ' δ₄ : ℝ}
    (hδ₄ : 0 < δ₄) (hδ₄β : δ₄ ≤ β / 2) (hδ₄δ : δ₄ ≤ δ' / 2) (m : ℕ) (r₁ r₂ r₃ r₄ : ℝ) :
    ∃ ϱ₀ : ℝ, r₁ ≤ ϱ₀ ∧ r₂ ≤ ϱ₀ ∧ r₃ ≤ ϱ₀ ∧ r₄ ≤ ϱ₀ ∧ 1 < ϱ₀ ∧
      δ₄ ≤ β - d * (Real.log L / (ϱ₀ - 1)) ∧
      2 * Real.log L ≤ (δ' - δ₄ / 2) * (ϱ₀ - 1) ∧
      ((m + 1 : ℕ) : ℝ) * Real.log L ≤ δ₄ / 32 * (ϱ₀ - 1) ∧
      2 * d * Real.log L ≤ δ₄ / 64 * (ϱ₀ - 1) := by
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast hL)
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  set M := (2 * (d : ℝ) + 2 + ((m + 1 : ℕ) : ℝ)) * Real.log L with hMdef
  have hM : 0 ≤ M := mul_nonneg (by positivity) hlog
  have hMt : 0 ≤ M / (δ₄ / 64) := div_nonneg hM (by positivity)
  refine ⟨max (max (max r₁ r₂) (max r₃ r₄)) (2 + M / (δ₄ / 64)),
    (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)),
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _)),
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  set ϱ₀ := max (max (max r₁ r₂) (max r₃ r₄)) (2 + M / (δ₄ / 64))
  have hR : 2 + M / (δ₄ / 64) ≤ ϱ₀ := le_max_right _ _
  have hX : 0 < ϱ₀ - 1 := by linarith
  have htX : M ≤ δ₄ / 64 * (ϱ₀ - 1) := by
    have h := (div_le_iff₀ (by positivity : (0 : ℝ) < δ₄ / 64)).1
      (show M / (δ₄ / 64) ≤ ϱ₀ - 1 by linarith)
    linarith
  have hdM : (d : ℝ) * Real.log L ≤ M := by rw [hMdef]; nlinarith
  have h2M : 2 * Real.log L ≤ M := by rw [hMdef]; nlinarith
  have h2dM : 2 * (d : ℝ) * Real.log L ≤ M := by rw [hMdef]; nlinarith
  have hmM : ((m + 1 : ℕ) : ℝ) * Real.log L ≤ M := by rw [hMdef]; nlinarith
  have hmono : ∀ {τ : ℝ}, δ₄ / 64 ≤ τ → δ₄ / 64 * (ϱ₀ - 1) ≤ τ * (ϱ₀ - 1) :=
    fun hτ ↦ mul_le_mul_of_nonneg_right hτ hX.le
  refine ⟨by linarith, ?_, ?_, ?_, h2dM.trans htX⟩
  · have h1 : (d : ℝ) * Real.log L ≤ β / 2 * (ϱ₀ - 1) :=
      hdM.trans (htX.trans (hmono (by linarith)))
    have h4 : (d : ℝ) * (Real.log L / (ϱ₀ - 1)) ≤ β / 2 := by
      rw [← mul_div_assoc, div_le_iff₀ hX]
      exact h1
    linarith
  · exact h2M.trans (htX.trans (hmono (by linarith)))
  · exact hmM.trans (htX.trans (hmono (by linarith)))

/-- **Monotonicity of the constants of the weighted bounds** (real arithmetic): the product
`K e₁ P (e₂ s) A ℓ E` of nonnegative factors increases when `e₁`, `e₂` and `s` do. -/
theorem mul_exp_mul_le_mul_exp_mul {K e₁ e₁' P e₂ e₂' s s' A ℓ E : ℝ} (hK : 0 ≤ K) (he₁ : 0 ≤ e₁)
    (hP : 0 ≤ P) (he₂ : 0 ≤ e₂) (hs : 0 ≤ s) (hA : 0 ≤ A) (hℓ : 0 ≤ ℓ) (hE : 0 ≤ E)
    (h₁ : e₁ ≤ e₁') (h₂ : e₂ ≤ e₂') (h₃ : s ≤ s') :
    K * e₁ * P * (e₂ * s) * A * ℓ * E ≤ K * e₁' * P * (e₂' * s') * A * ℓ * E := by
  have he₁' : 0 ≤ e₁' := he₁.trans h₁
  have he₂' : 0 ≤ e₂' := he₂.trans h₂
  gcongr

end LatticeGauge.Multiscale

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The inputs of the projected rough-divergence bounds at every uniformly averaging frame
family** (the first and third entries of T. Bałaban, CMP 99 (1985), 389, (3.42), p. 397, for `G′`
and (3.48), p. 398, at the kernel of the family, on the whole torus). If `Φ` is uniformly averaging
at `(M₀, a, γ, ε₁, ϱ, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for
`L ≥ 2`, `a > 0` there are `B₁, B₃, B₂ ≥ 0`, rates `δ', β, δ₂ > 0`, a separation `ϱ₁`, `ε₂ > 0` and
`ν₀` such that on every torus with `M₀ ≤ L N`, `ν₀ ≤ N`, for every geometry separated by
`ϱ' ≥ ϱ₁`, axial order, contour choice and field whose plaquettes are within `ε ℓ(p)^{-2}` of `1`
(read through `φ`), `ε ≤ ε₂`, the kernel `Q′` of `Φ` at the represented field `ρ ∘ φ ∘ U` reads one
cell per row with entries of norm at most `1`; the Dirichlet solution on the whole torus obeys
`‖(G′ f)(x)‖ ≤ B₁ ℓ(x)² e^{-δ' ρ_c(x)} m₀` for `f` on the cell of `c` with `‖f‖ ≤ m₀`
(`exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette` read through
`inv_multiscaleOperatorOn_univ_mulVec`); `‖(Q′ G′² Q′*)⁻¹(i, j)‖ √(ℓ_i^{d+4}) √(ℓ_j^{d+4}) ≤
B₃ e^{-β d(i, j)}` (`IsUniformAveragingFrame.exists_isUnit_and_norm_inv_cornerGreenSq`); and
`‖(G′ D* J)(z)‖ ≤ B₂ ℓ(z) e^{-δ₂ ρ_c(z)} H` for a bond field `J` on the cell of `c` with
`‖J‖ ≤ H` (`exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell` at the cell weights
`cellWeight a`). -/
theorem IsUniformAveragingFrame.exists_landau_conjTranspose_inputs [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) :
    ∃ B₁ δ' B₃ β B₂ δ₂ ϱ₁ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ B₁ ∧ 0 < δ' ∧ 0 ≤ B₃ ∧ 0 < β ∧ 0 ≤ B₂ ∧
      0 < δ₂ ∧ 0 < ε₂ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ν₀ ≤ N → ∀ ϱ' : ℝ, ϱ₁ ≤ ϱ' →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ' * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₂ →
      (∀ pl : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U pl) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω pl.site ^ 2) →
      (∀ b y, cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x) b y ≠ 0 →
        layerCorner L k Ω y.1 = b.1) ∧
      (∀ b y, ‖cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x) b y‖ ≤ 1) ∧
      (∀ (c : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c = c)
        (g : (ι → ZMod (towerSize L N K)) × κ → ℂ) (m₀ : ℝ),
        (∀ y, g y ≠ 0 → layerCorner L k Ω y.1 = c) → (∀ y, ‖euclideanField g y‖ ≤ m₀) → ∀ z,
        ‖euclideanField (dirichletSolution univ L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a g) z‖ ≤
          B₁ * layerScale L k Ω z ^ 2 *
            Real.exp (-(δ' * infLayerDist L k Ω (cellSites L k Ω c) (cellSites_nonempty hc) z)) *
              m₀) ∧
      (∀ i j : CornerIndex L k Ω univ κ,
        ‖(cornerGreenSq univ L k Ω (fun l ↦ ρ (φ (U l)))
          (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a)⁻¹ i j‖ *
          (Real.sqrt (layerScale L k Ω i.1.1 ^ (Fintype.card ι + 4)) *
            Real.sqrt (layerScale L k Ω j.1.1 ^ (Fintype.card ι + 4))) ≤
          B₃ * Real.exp (-(β * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω i.1.1 j.1.1))) ∧
      ∀ (c' : ι → ZMod (towerSize L N K)) (hc : layerCorner L k Ω c' = c')
        (J' : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
        (∀ e, J' e ≠ 0 → layerCorner L k Ω e.1.1 = c') → (∀ w, ‖euclideanField J' w‖ ≤ H) →
        ∀ z, ‖euclideanField (Function.extend Subtype.val
          ((multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a)⁻¹ *ᵥ
            (((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val)ᴴ *ᵥ J')) 0) z‖ ≤
          B₂ * layerScale L k Ω z *
            Real.exp (-(δ₂ * infLayerDist L k Ω (cellSites L k Ω c') (cellSites_nonempty hc) z)) *
              H := by
  classical
  obtain ⟨B₁, δ', ϱS, δ₀, ε₁', ν₀, hB₁, hδ', hδ₀, hε₁', hS1⟩ :=
    exists_norm_inv_multiscaleOperator_cellKernel_le_of_plaquette ι κ hL ha hγ
  obtain ⟨B₃, β, ϱK, ε₃, hB₃, hβ, hε₃, hK⟩ :=
    hΦ.exists_isUnit_and_norm_inv_cornerGreenSq hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨B₂, δ₂, ϱD, hB₂, hδ₂, hRD⟩ :=
    exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell ι κ L ha.le le_rfl hγ
  refine ⟨B₁, δ', B₃, β, B₂, δ₂, max (max ϱS ϱK) (max ϱD ϱ),
    min (min ε₁ ε₃) (min (ε₁' / (Cρ + 1)) (δ₀ / (C₀ + 1))), ν₀, hB₁, hδ', hB₃, hβ, hB₂, hδ₂,
    by positivity,
    fun N K _ k Ω hgeom hkK hM₀ hν ϱ' hϱ' hsep o ho ho' F hF U ε hε hεε hU ↦ ?_⟩
  have hL0 : 0 < L := by omega
  have hsep' {r : ℝ} (hr : r ≤ ϱ') := fun t ht htk x hx y hy ↦
    (mul_le_mul_of_nonneg_right hr (by positivity : (0 : ℝ) ≤ (L : ℝ) ^ t)).trans_lt
      (hsep t ht htk x hx y hy)
  have hϱS : ϱS ≤ ϱ' := ((le_max_left _ _).trans (le_max_left _ _)).trans hϱ'
  have hϱK : ϱK ≤ ϱ' := ((le_max_right _ _).trans (le_max_left _ _)).trans hϱ'
  have hϱD : ϱD ≤ ϱ' := ((le_max_left _ _).trans (le_max_right _ _)).trans hϱ'
  have hϱϱ : ϱ ≤ ϱ' := ((le_max_right _ _).trans (le_max_right _ _)).trans hϱ'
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
  obtain ⟨hMk, hQ⟩ := hΦ N K k Ω hgeom hkK hM₀ (hsep' hϱϱ) o ho ho' F hF U ε hε hεa hU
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
  have hG := hS1 (towerSize L N K) k Ω hgeom hνk (hsep' hϱS) o ho ho' (fun l ↦ ρ (φ (U l)))
    (fun c z ↦ Φ N K F U (layer k Ω c) z) (C₀ * ε) hMk (by positivity) hεd hQ (Cρ * ε)
    (by positivity) hεc hUρ
  refine ⟨hQ.supp, hQ.norm_apply_le, fun c hc g m₀ hgc hgm z ↦ ?_,
    (hK N K k Ω hgeom hkK hM₀ (hsep' hϱK) o ho ho' F hF U ε hε hεb hU univ
      (fun x _ ↦ mem_univ x)).2,
    fun c' hc J' H hH hJc hJH z ↦ hRD (towerSize L N K) k Ω ϱ' hgeom hϱD hsep _ _ hQ
      (cellWeight L k Ω a) (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) univ c' (cellSites_nonempty hc) J' H
      hH hJc hJH z⟩
  have hdir : dirichletSolution univ L k Ω (fun l ↦ ρ (φ (U l)))
      (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a g =
      (multiscaleOperator L k Ω (fun l ↦ ρ (φ (U l)))
        (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a)⁻¹ *ᵥ g :=
    funext fun q ↦ by
      unfold dirichletSolution
      exact (Subtype.val_injective.extend_apply _ (0 : (ι → ZMod (towerSize L N K)) × κ → ℂ)
        (⟨q, mem_univ _⟩ : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ univ})).trans
          (congrFun (inv_multiscaleOperatorOn_univ_mulVec _ _ a g) ⟨q, mem_univ _⟩)
  rw [hdir]
  exact (hG c hc g m₀ hgc hgm z).1

/-- **The projected rough divergence `P D*` in weighted sup norms at every uniformly averaging frame
family** (the third entry of T. Bałaban, CMP 99 (1985), 389, (3.49), p. 399, in the weighted norms,
`P = I - R(U)`, `R(U)` the Landau projection (3.25)). If `Φ` is uniformly averaging at
`(M₀, a, γ, ε₁, ϱ, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`,
`a > 0` and `m ∈ ℕ` there are `C₁ ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that on every torus
with `M₀ ≤ L N`, `ν₀ ≤ N`, for every geometry separated by `ϱ₀`, axial order, contour choice and
field whose plaquettes are within `ε ℓ(p)^{-2}` of `1` (read through `φ`), `ε ≤ ε₂`, on the whole
torus for the represented field `ρ ∘ φ ∘ U` and the kernel of `Φ`: for every rate `0 ≤ λ ≤ λ₀`,
corner `c₀` and bond field with `‖J(x, μ)‖ ≤ A ℓ(x)^{m+1} e^{-λ d(x, c₀)}`,
`‖(P D* J)(y)‖ ≤ C₁ A ℓ(y)^m e^{-λ d(y, c₀)}` at every colour component (`m = 0`: `X₁ → Y₀`;
`m = 1`: `X₂ → Y₁`). The proof:
`norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_pow` with its inputs from
`IsUniformAveragingFrame.exists_landau_conjTranspose_inputs`, at `δ₄ = min (β/2, δ'/2, δ₂/2, 1)`,
`b = λ₀ = δ₄/32`, the separation of `exists_separation_le_of_rates_projected`, and constants made
uniform in `λ` by `layerSumConst_le_layerSumBound`. AGAINST THE PRINT: (3.49) is stated for the
operators on a domain `Ω₀` with Dirichlet conditions and the averages `Q_j(U)` of (3.15) under
(3.35); here the whole torus, the kernel of a uniformly averaging frame family and the plaquettes
only. -/
theorem IsUniformAveragingFrame.exists_norm_one_sub_landau_conjTranspose_le_pow [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (m : ℕ) :
    ∃ C₁ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₁ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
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
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A : ℝ), 0 ≤ A →
      (∀ w, ‖euclideanField J w‖ ≤ A * layerScale L k Ω w.1 ^ (m + 1) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω w.1 c₀))) →
      ∀ y : {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ (univ : Finset _)},
        ‖((1 - multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
            (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a) *ᵥ
          (((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val)ᴴ *ᵥ J)) y‖ ≤
        C₁ * A * layerScale L k Ω y.1.1 ^ m *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω y.1.1 c₀)) := by
  classical
  obtain ⟨B₁, δ', B₃, β, B₂, δ₂, ϱ₁, ε₂, ν₀, hB₁, hδ', hB₃, hβ, hB₂, hδ₂, hε₂, H⟩ :=
    hΦ.exists_landau_conjTranspose_inputs hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨δ₄, hδ₄def⟩ : ∃ δ₄ : ℝ, δ₄ = min (min (min (β / 2) (δ' / 2)) (δ₂ / 2)) 1 := ⟨_, rfl⟩
  have hδ₄ : 0 < δ₄ := by
    rw [hδ₄def]
    exact lt_min (lt_min (lt_min (half_pos hβ) (half_pos hδ')) (half_pos hδ₂)) one_pos
  have hδ₄β : δ₄ ≤ β / 2 := by
    rw [hδ₄def]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₄δ' : δ₄ ≤ δ' / 2 := by
    rw [hδ₄def]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₄₂ : δ₄ ≤ δ₂ / 2 := by
    rw [hδ₄def]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ₄1 : δ₄ ≤ 1 := by
    rw [hδ₄def]
    exact min_le_right _ _
  obtain ⟨ϱ₀, hϱ₁ϱ₀, -, -, -, hϱ₀1, hδ₄a, hq, hmL, hcond⟩ :=
    exists_separation_le_of_rates_projected (Fintype.card ι) (by omega : 1 ≤ L) hδ₄ hδ₄β hδ₄δ' m
      ϱ₁ ϱ₁ ϱ₁ ϱ₁
  have hL0 : 0 < L := by omega
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hX : 0 ≤ ϱ₀ - 1 := by linarith
  have hS₁ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) := layerSumConst_nonneg _ _ _
  have hS₂ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2) := layerSumConst_nonneg _ _ _
  have hT₁ : 0 ≤ layerSumBound (Fintype.card ι) L (δ₄ / 2 / 2 - δ₄ / 32 - δ₄ / 32) :=
    layerSumBound_nonneg _ _ _
  have hb0 : (0 : ℝ) ≤ δ₄ / 32 := by positivity
  have hδ₄c : δ₄ ≤ δ₂ - δ₄ / 32 := by linarith
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
  have hbL : Real.log L ≤ δ₄ / 32 * (ϱ₀ - 1) := (le_mul_of_one_le_left hlog hm1).trans hmL
  have hmB : (m : ℝ) * Real.log L ≤ δ₄ / 32 * (ϱ₀ - 1) :=
    (mul_le_mul_of_nonneg_right (by push_cast; linarith) hlog).trans hmL
  have hsum : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 2 / 2 / 2 * (ϱ₀ - 1) :=
    hcond.trans (mul_le_mul_of_nonneg_right (by linarith) hX)
  refine ⟨(B₁ * (L : ℝ) ^ 2 * Real.exp ((δ₄ / 2 + δ₄ / 2) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) * (Fintype.card κ * (Fintype.card κ *
          (B₃ * (Fintype.card κ * (B₂ * L * Real.exp ((δ₂ - δ₄ / 32) * Fintype.card ι)) *
            Real.exp ((δ₂ - δ₄ / 32) * Fintype.card ι)) * (L : ℝ) ^ Fintype.card ι *
              (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₄ / 2))) *
            Real.exp (δ₄ / 2 * Fintype.card ι))) *
          Real.exp (δ₄ / 32 * Fintype.card ι) * (L : ℝ) ^ m *
          (Real.exp (Fintype.card ι) *
            layerSumBound (Fintype.card ι) L (δ₄ / 2 / 2 - δ₄ / 32 - δ₄ / 32))),
    δ₄ / 32, ϱ₀, ε₂, ν₀, by positivity, by positivity, hε₂,
    fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU lam hlam hlamle c₀ J A hA hJ y ↦
      ?_⟩
  have h := H N K k Ω hgeom hkK hM₀ hν ϱ₀ hϱ₁ϱ₀ hsep o ho ho' F hF U ε hε hεε hU
  have hrateB : 0 < δ₄ / 2 / 2 - δ₄ / 32 - lam := by linarith only [hlamle, hδ₄]
  have hcornerB : 2 * Fintype.card ι * Real.log L ≤
      (δ₄ / 2 / 2 - δ₄ / 32 - lam) / 2 * (ϱ₀ - 1) :=
    hcond.trans (mul_le_mul_of_nonneg_right (by linarith only [hlamle, hδ₄]) hX)
  have hBw := norm_one_sub_multiscaleLandauProjection_mulVec_conjTranspose_le_pow hgeom hsep hϱ₀1
    h.1 h.2.1 univ hB₁ hB₃ hB₂ hb0 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hδ₄ hδ₄a hδ₄c hbL hq hsum m hmB
    hlam hrateB hcornerB c₀ J hA hJ y
  have haB : δ₄ / 2 / 2 - δ₄ / 32 - lam ≤ 1 := by linarith only [hδ₄1, hlam, hδ₄]
  refine hBw.trans (mul_exp_mul_le_mul_exp_mul (by positivity) (Real.exp_pos _).le (by positivity)
    (Real.exp_pos _).le (layerSumConst_nonneg _ _ _) hA
    (pow_nonneg (layerScale_pos hL0 _).le _) (Real.exp_pos _).le
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hlamle hd)) (Real.exp_le_exp.2 ?_)
    (layerSumConst_le_layerSumBound (by linarith only [hδ₄]) (by linarith only [hlamle]) haB))
  calc (δ₄ / 2 / 2 - δ₄ / 32 - lam) * (Fintype.card ι : ℝ) ≤ 1 * Fintype.card ι :=
        mul_le_mul_of_nonneg_right haB hd
    _ = Fintype.card ι := one_mul _

/-- **The field `G′ R D*` in weighted sup norms at every uniformly averaging frame family**
(T. Bałaban, CMP 99 (1985), 389: `R(U)` the Landau projection (3.25), `G′ R D* = G′ D* - G′ P D*`,
`P = I - R(U)`, p. 399; the first and third entries of (3.42) and the third entry of
(3.49)). If `Φ` is uniformly averaging at
`(M₀, a, γ, ε₁, ϱ, C₀)` with `γ, ε₁ > 0`, `C₀ ≥ 0`, and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `L ≥ 2`,
`a > 0` and `m ∈ ℕ` there are `C₂ ≥ 0`, `λ₀ > 0`, `ϱ₀`, `ε₂ > 0` and `ν₀` such that on every torus
with `M₀ ≤ L N`, `ν₀ ≤ N`, for every geometry separated by `ϱ₀`, axial order, contour choice and
field whose plaquettes are within `ε ℓ(p)^{-2}` of `1` (read through `φ`), `ε ≤ ε₂`, on the whole
torus for the represented field `ρ ∘ φ ∘ U` and the kernel of `Φ`: for every rate `0 ≤ λ ≤ λ₀`,
corner `c₀` and bond field with `‖J(x, μ)‖ ≤ A ℓ(x)^{m+1} e^{-λ d(x, c₀)}`,
`‖(G′ R D* J)(z)‖ ≤ C₂ A ℓ(z)^{m+2} e^{-λ d(z, c₀)}` (`m = 0`: `X₁ → Y₂`). The proof:
`norm_extend_inv_multiscaleOperatorOn_landau_conjTranspose_le_pow` with its inputs from
`IsUniformAveragingFrame.exists_landau_conjTranspose_inputs`, at `δ₄ = min (β/2, δ'/2, δ₂/2, 1)`,
`b = λ₀ = δ₄/32`, the separation of `exists_separation_le_of_rates_projected`, and constants made
uniform in `λ` by `layerSumConst_le_layerSumBound`. AGAINST THE PRINT: (3.49) is stated for the
operators on a domain `Ω₀` with Dirichlet conditions and the averages `Q_j(U)` of (3.15) under
(3.35); here the whole torus, the kernel of a uniformly averaging frame family and the plaquettes
only. -/
theorem IsUniformAveragingFrame.exists_norm_landau_conjTranspose_le_pow [NeZero L]
    {φ : G →* unitary B} {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a γ ε₁ ϱ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a γ ε₁ ϱ C₀ Φ) (hγ : 0 < γ) (hε₁ : 0 < ε₁)
    (hC₀ : 0 ≤ C₀) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) [Nonempty ι] (hL : 2 ≤ L) (ha : 0 < a) (m : ℕ) :
    ∃ C₂ lam₀ ϱ₀ ε₂ : ℝ, ∃ ν₀ : ℕ, 0 ≤ C₂ ∧ 0 < lam₀ ∧ 0 < ε₂ ∧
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
      ∀ (c₀ : ι → ZMod (towerSize L N K))
        (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (A : ℝ), 0 ≤ A →
      (∀ w, ‖euclideanField J w‖ ≤ A * layerScale L k Ω w.1 ^ (m + 1) *
        Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω w.1 c₀))) →
      ∀ z : ι → ZMod (towerSize L N K),
        ‖euclideanField (Function.extend Subtype.val
          ((multiscaleOperatorOn univ L k Ω (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a)⁻¹ *ᵥ
            (multiscaleLandauProjection univ L k Ω (fun l ↦ ρ (φ (U l)))
                (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) a *ᵥ
              (((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val)ᴴ *ᵥ J)))
          0) z‖ ≤
        C₂ * A * layerScale L k Ω z ^ (m + 2) *
          Real.exp (-(lam * layerDist (SimpleGraph.addCayley (Set.range fun μ : ι ↦
            (Pi.single μ 1 : ι → ZMod (towerSize L N K)))) (L : ℝ) k Ω z c₀)) := by
  classical
  obtain ⟨B₁, δ', B₃, β, B₂, δ₂, ϱ₁, ε₂, ν₀, hB₁, hδ', hB₃, hβ, hB₂, hδ₂, hε₂, H⟩ :=
    hΦ.exists_landau_conjTranspose_inputs hγ hε₁ hC₀ hCρ hρ hL ha
  obtain ⟨δ₄, hδ₄def⟩ : ∃ δ₄ : ℝ, δ₄ = min (min (min (β / 2) (δ' / 2)) (δ₂ / 2)) 1 := ⟨_, rfl⟩
  have hδ₄ : 0 < δ₄ := by
    rw [hδ₄def]
    exact lt_min (lt_min (lt_min (half_pos hβ) (half_pos hδ')) (half_pos hδ₂)) one_pos
  have hδ₄β : δ₄ ≤ β / 2 := by
    rw [hδ₄def]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hδ₄δ' : δ₄ ≤ δ' / 2 := by
    rw [hδ₄def]
    exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hδ₄₂ : δ₄ ≤ δ₂ / 2 := by
    rw [hδ₄def]
    exact (min_le_left _ _).trans (min_le_right _ _)
  have hδ₄1 : δ₄ ≤ 1 := by
    rw [hδ₄def]
    exact min_le_right _ _
  obtain ⟨ϱ₀, hϱ₁ϱ₀, -, -, -, hϱ₀1, hδ₄a, hq, hmL, hcond⟩ :=
    exists_separation_le_of_rates_projected (Fintype.card ι) (by omega : 1 ≤ L) hδ₄ hδ₄β hδ₄δ' m
      ϱ₁ ϱ₁ ϱ₁ ϱ₁
  have hL0 : 0 < L := by omega
  have hd : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
  have hlog : 0 ≤ Real.log L := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ L))
  have hX : 0 ≤ ϱ₀ - 1 := by linarith
  have hS₁ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) := layerSumConst_nonneg _ _ _
  have hS₂ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2) := layerSumConst_nonneg _ _ _
  have hS₃ : 0 ≤ layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2 / 2) := layerSumConst_nonneg _ _ _
  have hT₂ : 0 ≤ layerSumBound (Fintype.card ι) L (δ₄ / 2 / 2 / 2 - δ₄ / 32 - δ₄ / 32 - δ₄ / 32) :=
    layerSumBound_nonneg _ _ _
  have hb0 : (0 : ℝ) ≤ δ₄ / 32 := by positivity
  have hδ₄c : δ₄ ≤ δ₂ - δ₄ / 32 := by linarith
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 1 m
  have hbL : Real.log L ≤ δ₄ / 32 * (ϱ₀ - 1) := (le_mul_of_one_le_left hlog hm1).trans hmL
  have hsum' : 2 * Fintype.card ι * Real.log L ≤ δ₄ / 2 / 2 / 2 / 2 * (ϱ₀ - 1) :=
    hcond.trans (mul_le_mul_of_nonneg_right (by linarith) hX)
  refine ⟨((B₂ + B₁ * Real.exp ((δ₄ / 2 / 2 + δ₄ / 2 / 2) * Fintype.card ι) *
          layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2 / 2) *
          (Fintype.card κ * (B₁ * (L : ℝ) ^ 2 * Real.exp ((δ₄ / 2 + δ₄ / 2) * Fintype.card ι) *
        layerSumConst (Fintype.card ι) L (δ₄ / 2 / 2) * (Fintype.card κ * (Fintype.card κ *
          (B₃ * (Fintype.card κ * (B₂ * L * Real.exp ((δ₂ - δ₄ / 32) * Fintype.card ι)) *
            Real.exp ((δ₂ - δ₄ / 32) * Fintype.card ι)) * (L : ℝ) ^ Fintype.card ι *
              (Fintype.card κ * layerSumConst (Fintype.card ι) L (δ₄ / 2))) *
            Real.exp (δ₄ / 2 * Fintype.card ι))))) * L) *
          Real.exp (2 * (δ₄ / 32) * Fintype.card ι) * (L : ℝ) ^ (m + 1) *
          (Real.exp (Fintype.card ι) *
            layerSumBound (Fintype.card ι) L (δ₄ / 2 / 2 / 2 - δ₄ / 32 - δ₄ / 32 - δ₄ / 32))),
    δ₄ / 32, ϱ₀, ε₂, ν₀, by positivity, by positivity, hε₂,
    fun N K _ k Ω hgeom hkK hM₀ hν hsep o ho ho' F hF U ε hε hεε hU lam hlam hlamle c₀ J A hA hJ z ↦
      ?_⟩
  have h := H N K k Ω hgeom hkK hM₀ hν ϱ₀ hϱ₁ϱ₀ hsep o ho ho' F hF U ε hε hεε hU
  have hrateC : 0 < δ₄ / 2 / 2 / 2 - δ₄ / 32 - δ₄ / 32 - lam := by linarith only [hlamle, hδ₄]
  have hcornerC : 2 * Fintype.card ι * Real.log L ≤
      (δ₄ / 2 / 2 / 2 - δ₄ / 32 - δ₄ / 32 - lam) / 2 * (ϱ₀ - 1) :=
    hcond.trans (mul_le_mul_of_nonneg_right (by linarith only [hlamle, hδ₄]) hX)
  have hCw := norm_extend_inv_multiscaleOperatorOn_landau_conjTranspose_le_pow hgeom hsep hϱ₀1
    h.1 h.2.1 univ hB₁ hB₃ hB₂ hb0 h.2.2.1 h.2.2.2.1 h.2.2.2.2 hδ₄ hδ₄a hδ₄c hbL hq hsum' m hmL
    hlam hrateC hcornerC c₀ J hA hJ z
  rw [show 1 + (m + 1) = m + 2 by omega,
    mul_right_comm _ ((L : ℝ) ^ (m + 1)) (Real.exp (2 * lam * Fintype.card ι))] at hCw
  have haC : δ₄ / 2 / 2 / 2 - δ₄ / 32 - δ₄ / 32 - lam ≤ 1 := by linarith only [hδ₄1, hlam, hδ₄]
  refine hCw.trans (mul_exp_mul_le_mul_exp_mul (by positivity) (Real.exp_pos _).le (by positivity)
    (Real.exp_pos _).le (layerSumConst_nonneg _ _ _) hA
    (pow_nonneg (layerScale_pos hL0 _).le _) (Real.exp_pos _).le
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith only [hlamle]) hd))
    (Real.exp_le_exp.2 ?_)
    (layerSumConst_le_layerSumBound (by linarith only [hδ₄]) (by linarith only [hlamle]) haC))
  calc (δ₄ / 2 / 2 / 2 - δ₄ / 32 - δ₄ / 32 - lam) * (Fintype.card ι : ℝ) ≤ 1 * Fintype.card ι :=
        mul_le_mul_of_nonneg_right haC hd
    _ = Fintype.card ι := one_mul _

end LatticeGauge

/-- info:
'LatticeGauge.Multiscale.exists_separation_le_of_rates_projected'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.exists_separation_le_of_rates_projected

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_landau_conjTranspose_inputs'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_landau_conjTranspose_inputs

/-- info:
'LatticeGauge.Multiscale.mul_exp_mul_le_mul_exp_mul'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.Multiscale.mul_exp_mul_le_mul_exp_mul

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_one_sub_landau_conjTranspose_le_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_one_sub_landau_conjTranspose_le_pow

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_landau_conjTranspose_le_pow'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_landau_conjTranspose_le_pow
