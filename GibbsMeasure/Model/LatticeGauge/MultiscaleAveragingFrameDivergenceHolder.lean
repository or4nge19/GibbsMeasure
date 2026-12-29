/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrame
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenDivergenceHolder

/-!
# The transported Hölder bound of `G′ D*` for uniformly averaging frame families

For a frame family `Φ` that is uniformly averaging at the coupling `a₀`
(`IsUniformAveragingFrame`) and a representation `ρ` with `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, the kernel
`Q' = cellKernelMatrix … Φ` of the represented field `ρ ∘ φ ∘ U` is an averaging of the cells with
lower bound `γ` at `a₀`, and the plaquettes of `ρ ∘ φ ∘ U` are within `Cρ ε ℓ(p)⁻²` of `1` when
those of `φ ∘ U` are within `ε ℓ(p)⁻²`. With every cell weight between `cellWeight a₀` and
`cellWeight a₁`, `Multiscale.exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le`
then bounds the transported differences of `u = ext (A_S⁻¹ (D P_S)ᴴ J)` for every Dirichlet set
`S ⊇ Ω 1` and every bond field `J` on the tails of one cell:

* `IsUniformAveragingFrame.exists_norm_pathHolonomy_inv_multiscaleOperatorW_sub_le`:
  `‖T_w u(x_w) - u(x)‖ ≤ BH ℓ(x)^{1-β} |w|^β e^{-δ ρ_c(x)} H` for every word `w` of length at most
  `ℓ(x)` and `0 ≤ β ≤ β₀ < 1`, with `εF`, `BH`, `δ`, `ϱF` chosen from `ι`, the colours, `L`,
  `a₀ ≤ a₁`, `γ`, `ε₁`, `Cρ` and `β₀` before the torus, the depth, the domains, the contour choice,
  the field, the weights, the Dirichlet set and the source;

* `IsUniformAveragingFrame.exists_norm_pathHolonomy_balabanCellWeight_sub_le`: the same at the
  cell weights `balabanCellWeight a` of the couplings of T. Bałaban, CMP 99 (1985), 389, (3.24),
  for a family uniformly averaging at `a (1 - L⁻²)` (`balabanCellWeight_mem_Icc`);

* `exists_norm_pathHolonomy_contourFrame_balabanCellWeight_sub_le`: the same for the frames
  `contourFrame` of the tower of the field (`exists_isUniformAveragingFrame_contourFrame` at the
  coupling `a (1 - L⁻²)`, `L ≥ 2`); the averaging of the cells, the cell weights and the
  plaquettes of the represented field are discharged at these objects.

Only the conclusion `IsCellAverage` of the family is read, so the weights may vary from cell to
cell.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The transported Hölder bound of `G′ D*` for every uniformly averaging frame family**: if `Φ`
is uniformly averaging at `(M₀, a₀, γ, ε₁, ϱ₁, C₀)` with `a₀ ≥ 0`, `γ > 0`, `ε₁ > 0`, and
`‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, then for `a₁ ≥ a₀` and `β₀ < 1` there are `εF > 0`, `BH ≥ 0`, `δ > 0`
and `ϱF` such that on every tower torus with `M₀ ≤ L N`, for every depth `k ≤ K`, multiscale
geometry separated by `ϱ ≥ max ϱF ϱ₁`, axial order, contour choice and field whose plaquettes are
within `ε ℓ(p)^{-2}` of `1` (`ε ≤ εF`), all cell weights `cellWeight a₀ ≤ W ≤ cellWeight a₁`,
Dirichlet set `S ⊇ Ω 1`, cell of a corner `c` and bond field `J` read only on bonds whose initial
site lies in that cell with `‖J_b‖ ≤ H`, the extension `u` by `0` of `A_S⁻¹ (D P_S)ᴴ J` (`A_S` the
principal submatrix on `S` of `multiscaleOperatorW` of the kernel of `Φ` at the represented field
`ρ ∘ φ ∘ U`) obeys `‖T_w u(x_w) - u(x)‖ ≤ BH ℓ(x)^{1-β} |w|^β e^{-δ ρ_c(x)} H` at every site `x`,
for every word `w` from `x` of length at most `ℓ(x)` and every `0 ≤ β ≤ β₀`
(`Multiscale.exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le` with the
family's `IsCellAverage`; the plaquettes of `ρ ∘ φ ∘ U` are within `Cρ ε ℓ(p)^{-2}` of `1`, and
`εF = min ε₁ (εH / (Cρ + 1))`). -/
theorem IsUniformAveragingFrame.exists_norm_pathHolonomy_inv_multiscaleOperatorW_sub_le
    [NeZero L] [Nonempty ι] {φ : G →* unitary B}
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a₀ γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a₀ γ ε₁ ϱ₁ C₀ Φ) (ha₀ : 0 ≤ a₀) (hγ : 0 < γ)
    (hε₁ : 0 < ε₁) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) {a₁ β₀ : ℝ} (ha₀₁ : a₀ ≤ a₁) (hβ₀ : β₀ < 1) :
    ∃ εF > 0, ∃ BH δ ϱF : ℝ, 0 ≤ BH ∧ 0 < δ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ∀ ϱ : ℝ, ϱF ≤ ϱ → ϱ₁ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εF →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ W : (ι → ZMod (towerSize L N K)) → ℝ, (∀ c, cellWeight L k Ω a₀ c ≤ W c) →
        (∀ c, W c ≤ cellWeight L k Ω a₁ c) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      ∀ (c : ι → ZMod (towerSize L N K))
        (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
        (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
        (∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c) → (∀ b, ‖euclideanField J b‖ ≤ H) →
      ∀ (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L k Ω x → ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ ρ (φ (U l))) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField (Function.extend Subtype.val
              (((multiscaleOperatorW (fun l ↦ ρ (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) W).submatrix
                  Subtype.val Subtype.val :
                Matrix {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S}
                  {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
                (((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val)ᴴ *ᵥ J)) 0)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
            euclideanField (Function.extend Subtype.val
              (((multiscaleOperatorW (fun l ↦ ρ (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) W).submatrix
                  Subtype.val Subtype.val :
                Matrix {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S}
                  {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
                (((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
          BH * layerScale L k Ω x ^ (1 - β) * (w.length : ℝ) ^ β *
            Real.exp (-(δ * infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC
              x)) * H := by
  obtain ⟨εH, hεH, BH, δ, ϱH, hBH, hδ, hmain⟩ :=
    exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le ι κ L ha₀ ha₀₁ hγ hβ₀
  have hCρ1 : 0 < Cρ + 1 := by linarith
  refine ⟨min ε₁ (εH / (Cρ + 1)), lt_min hε₁ (div_pos hεH hCρ1), BH, δ, ϱH, hBH, hδ, ?_⟩
  intro N K _ k Ω hgeom hkK hM₀ ϱ hϱH hϱ₁ hsep o ho ho' F hF U ε hε hεF hU W hW₀ hW₁ S hS c hC J
    H hH hJc hJH x w hw β hβ hββ₀
  have hsep₁ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₁ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱ₁ (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  have hQ := (hΦ N K k Ω hgeom hkK hM₀ hsep₁ o ho ho' F hF U ε hε
    (hεF.trans (min_le_left _ _)) hU).2
  have hCε : Cρ * ε ≤ εH := by
    have h1 : ε ≤ εH / (Cρ + 1) := hεF.trans (min_le_right _ _)
    rw [le_div_iff₀ hCρ1] at h1
    calc Cρ * ε ≤ (Cρ + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε
      _ = ε * (Cρ + 1) := mul_comm _ _
      _ ≤ εH := h1
  have hUΩ : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.site ∈ Ω 1 →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p :
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
          EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
        εH / layerScale L k Ω p.site ^ 2 := by
    intro p _
    have hmap : plaquetteHolonomy (Pi.single · 1) (fun l ↦ ρ (φ (U l))) p =
        ρ (φ (plaquetteHolonomy (Pi.single · 1) U p)) := by
      simp [plaquetteHolonomy, squareHolonomy]
    rw [hmap]
    calc _ ≤ Cρ * ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ := hρ _
      _ ≤ Cρ * (ε / layerScale L k Ω p.site ^ 2) := mul_le_mul_of_nonneg_left (hU p) hCρ
      _ = Cρ * ε / layerScale L k Ω p.site ^ 2 := by ring
      _ ≤ εH / layerScale L k Ω p.site ^ 2 := div_le_div_of_nonneg_right hCε (by positivity)
  exact hmain (towerSize L N K) k Ω ϱ hgeom hϱH hsep _ _ hQ W hW₀ hW₁ S hS hUΩ c hC J H hH hJc
    hJH x w hw β hβ hββ₀

/-- **The transported Hölder bound of `G′ D*` at Bałaban's cell weights, for every uniformly
averaging frame family**: the weights `balabanCellWeight a` (the couplings `a_j` of the cells of
layer `j` of T. Bałaban, CMP 99 (1985), 389, (3.24)) lie between `cellWeight (a (1 - L⁻²))` and
`cellWeight a` (`balabanCellWeight_mem_Icc`), so for a family uniformly averaging at `a (1 - L⁻²)`
with `γ, ε₁ > 0` and `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`,
`IsUniformAveragingFrame.exists_norm_pathHolonomy_inv_multiscaleOperatorW_sub_le` gives
`‖T_w u(x_w) - u(x)‖ ≤ BH ℓ(x)^{1-β} |w|^β e^{-δ ρ_c(x)} H` for the operator
`multiscaleOperatorW … (balabanCellWeight a)`, every `S ⊇ Ω 1`, every word of length at most `ℓ(x)`
and every `0 ≤ β ≤ β₀ < 1`, with `εF`, `BH`, `δ`, `ϱF` chosen before the torus, the depth, the
domains, the field, the Dirichlet set and the source. -/
theorem IsUniformAveragingFrame.exists_norm_pathHolonomy_balabanCellWeight_sub_le
    [NeZero L] [Nonempty ι] {φ : G →* unitary B}
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    {a : ℝ} (hΦ : IsUniformAveragingFrame L M₀ φ ρ (a * (1 - 1 / (L : ℝ) ^ 2)) γ ε₁ ϱ₁ C₀ Φ)
    (ha : 0 < a) (hγ : 0 < γ) (hε₁ : 0 < ε₁) {Cρ : ℝ} (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) {β₀ : ℝ} (hβ₀ : β₀ < 1) :
    ∃ εF > 0, ∃ BH δ ϱF : ℝ, 0 ≤ BH ∧ 0 < δ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ∀ ϱ : ℝ, ϱF ≤ ϱ → ϱ₁ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ εF →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      ∀ (c : ι → ZMod (towerSize L N K))
        (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
        (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
        (∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c) → (∀ b, ‖euclideanField J b‖ ≤ H) →
      ∀ (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L k Ω x → ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ ρ (φ (U l))) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField (Function.extend Subtype.val
              (((multiscaleOperatorW (fun l ↦ ρ (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))
                  (balabanCellWeight L k Ω a)).submatrix Subtype.val Subtype.val :
                Matrix {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S}
                  {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
                (((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val)ᴴ *ᵥ J)) 0)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
            euclideanField (Function.extend Subtype.val
              (((multiscaleOperatorW (fun l ↦ ρ (φ (U l)))
                  (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))
                  (balabanCellWeight L k Ω a)).submatrix Subtype.val Subtype.val :
                Matrix {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S}
                  {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
                (((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
          BH * layerScale L k Ω x ^ (1 - β) * (w.length : ℝ) ^ β *
            Real.exp (-(δ * infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC
              x)) * H := by
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL)
  have ha₀ : 0 ≤ a * (1 - 1 / (L : ℝ) ^ 2) :=
    mul_nonneg ha.le (sub_nonneg.2 ((div_le_one (by positivity)).2 hL2))
  have ha₀₁ : a * (1 - 1 / (L : ℝ) ^ 2) ≤ a :=
    mul_le_of_le_one_right ha.le (sub_le_self _ (by positivity))
  obtain ⟨εF, hεF, BH, δ, ϱF, hBH, hδ, hmain⟩ :=
    hΦ.exists_norm_pathHolonomy_inv_multiscaleOperatorW_sub_le ha₀ hγ hε₁ hCρ hρ ha₀₁ hβ₀
  refine ⟨εF, hεF, BH, δ, ϱF, hBH, hδ, ?_⟩
  intro N K _ k Ω hgeom hkK hM₀ ϱ hϱF hϱ₁ hsep o ho ho' F hF U ε hε hεε hU S hS c hC J H hH hJc
    hJH x w hw β hβ hββ₀
  exact hmain N K k Ω hgeom hkK hM₀ ϱ hϱF hϱ₁ hsep o ho ho' F hF U ε hε hεε hU
    (balabanCellWeight L k Ω a) (fun c ↦ (balabanCellWeight_mem_Icc ha hL c).1)
    (fun c ↦ (balabanCellWeight_mem_Icc ha hL c).2) S hS c hC J H hH hJc hJH x w hw β hβ hββ₀

/-- **The transported Hölder bound of `G′ D*` for the contour frames of the tower at Bałaban's cell
weights**: for a unitary representation `ρ` with `‖ρ u - 1‖ ≤ Cρ ‖u - 1‖`, `L ≥ 2`, `a > 0` and
`β₀ < 1` there are `εF > 0`, `BH ≥ 0`, `δ > 0` and `ϱF` such that on every tower torus, for every
depth `k ≤ K`, multiscale geometry separated by `ϱ ≥ ϱF`, axial order, contour choice and field
`U` whose plaquettes are within `ε ℓ(p)^{-2}` of `1` (`ε ≤ εF`), Dirichlet set `S ⊇ Ω 1`, cell of a
corner `c` and bond field `J` read only on bonds whose initial site lies in that cell with
`‖J_b‖ ≤ H`, the extension `u` by `0` of `A_S⁻¹ (D P_S)ᴴ J`, `A_S` the principal submatrix on `S`
of `multiscaleOperatorW (ρ ∘ U) Q' (balabanCellWeight a)` with `Q'` the kernel of the frames
`contourFrame` of the tower `levelFieldN` of `U`, obeys
`‖T_w u(x_w) - u(x)‖ ≤ BH ℓ(x)^{1-β} |w|^β e^{-δ ρ_c(x)} H` for every word of length at most `ℓ(x)`
and every `0 ≤ β ≤ β₀`. Three hypotheses of
`Multiscale.exists_norm_pathHolonomy_apply_sub_extend_inv_multiscaleOperatorW_le` are discharged
here at the represented field of the tower: the averaging of the cells by
`exists_isUniformAveragingFrame_contourFrame` at the coupling `a (1 - L⁻²)`, the weights by
`balabanCellWeight_mem_Icc`, the plaquettes of `ρ ∘ U` based in `Ω 1` from those of `U`
(`IsUniformAveragingFrame.exists_norm_pathHolonomy_balabanCellWeight_sub_le`); the geometry, the
field, `S ⊇ Ω 1` and the source stay data. -/
theorem exists_norm_pathHolonomy_contourFrame_balabanCellWeight_sub_le [Nonempty ι] [NeZero L]
    (ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) {Cρ : ℝ}
    (hCρ : 0 ≤ Cρ)
    (hρ : ∀ u : unitary B, ‖(ρ u : EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ) - 1‖ ≤
      Cρ * ‖(u : B) - 1‖) (hL : 2 ≤ L) {a β₀ : ℝ} (ha : 0 < a) (hβ₀ : β₀ < 1) :
    ∃ εF > 0, ∃ BH δ ϱF : ℝ, 0 ≤ BH ∧ 0 < δ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → ∀ ϱ : ℝ, ϱF ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary B) (ε : ℝ), 0 ≤ ε → ε ≤ εF →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ S : Finset (ι → ZMod (towerSize L N K)), Ω 1 ⊆ S →
      ∀ (c : ι → ZMod (towerSize L N K))
        (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
        (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
        (∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c) → (∀ b, ‖euclideanField J b‖ ≤ H) →
      ∀ (x : ι → ZMod (towerSize L N K)) (w : List (ι × Bool)),
        (w.length : ℝ) ≤ layerScale L k Ω x → ∀ β : ℝ, 0 ≤ β → β ≤ β₀ →
        ‖((pathHolonomy (Pi.single · 1 : ι → ι → ZMod (towerSize L N K))
              (fun l ↦ ρ (U l)) x w :
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) :
              EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)
            (euclideanField (Function.extend Subtype.val
              (((multiscaleOperatorW (fun l ↦ ρ (U l))
                  (cellKernelMatrix L k Ω (fun c x ↦ contourFrame _ L N K F U (layer k Ω c) x ρ))
                  (balabanCellWeight L k Ω a)).submatrix Subtype.val Subtype.val :
                Matrix {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S}
                  {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
                (((torusDiffMatrix (fun l ↦ ρ (U l))).submatrix id Subtype.val)ᴴ *ᵥ J)) 0)
              (pathEnd (Pi.single · 1 : ι → ι → ZMod (towerSize L N K)) x w)) -
            euclideanField (Function.extend Subtype.val
              (((multiscaleOperatorW (fun l ↦ ρ (U l))
                  (cellKernelMatrix L k Ω (fun c x ↦ contourFrame _ L N K F U (layer k Ω c) x ρ))
                  (balabanCellWeight L k Ω a)).submatrix Subtype.val Subtype.val :
                Matrix {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S}
                  {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
                (((torusDiffMatrix (fun l ↦ ρ (U l))).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
          BH * layerScale L k Ω x ^ (1 - β) * (w.length : ℝ) ^ β *
            Real.exp (-(δ * infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC
              x)) * H := by
  have hL1 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL2 : (1 : ℝ) / (L : ℝ) ^ 2 < 1 := by
    rw [div_lt_one (by positivity)]
    nlinarith
  have ha' : 0 < a * (1 - 1 / (L : ℝ) ^ 2) := mul_pos ha (sub_pos.2 hL2)
  obtain ⟨γ, ε₁, ϱ₁, hγ, hε₁, hΦ⟩ :=
    exists_isUniformAveragingFrame_contourFrame (ι := ι) ρ hCρ hρ hL ha'
  obtain ⟨εF, hεF, BH, δ, ϱF, hBH, hδ, hmain⟩ :=
    hΦ.exists_norm_pathHolonomy_balabanCellWeight_sub_le ha hγ hε₁ hCρ hρ hβ₀
  refine ⟨εF, hεF, BH, δ, max ϱF ϱ₁, hBH, hδ, ?_⟩
  intro N K _ k Ω hgeom hkK ϱ hϱ hsep o ho ho' F hF U ε hε hεε hU S hS c hC J H hH hJc hJH x w
    hw β hβ hββ₀
  exact hmain N K k Ω hgeom hkK (Nat.zero_le _) ϱ (le_of_max_le_left hϱ) (le_of_max_le_right hϱ)
    hsep o ho ho' F hF U ε hε hεε hU S hS c hC J H hH hJc hJH x w hw β hβ hββ₀

end LatticeGauge

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_inv_multiscaleOperatorW_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_inv_multiscaleOperatorW_sub_le

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_balabanCellWeight_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_pathHolonomy_balabanCellWeight_sub_le

/-- info:
'LatticeGauge.exists_norm_pathHolonomy_contourFrame_balabanCellWeight_sub_le'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_norm_pathHolonomy_contourFrame_balabanCellWeight_sub_le
