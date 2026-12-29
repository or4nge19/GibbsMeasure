/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleAveragingFrame
public import GibbsMeasure.Model.LatticeGauge.MultiscaleGreenDivergenceEndpoint

/-!
# The rough-divergence bound of `G′ D*` for uniformly averaging frame families

For a frame family `Φ` that is uniformly averaging at the coupling `a₀`
(`IsUniformAveragingFrame`), the kernel `Q' = cellKernelMatrix … Φ` of the represented field is an
averaging of the cells with lower bound `γ` at `a₀` on every geometry of the family. With every cell
weight between `cellWeight a₀` and `cellWeight a₁`,
`Multiscale.exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell`
then bounds `G′ D* J` for every bond field `J` on the tails of one cell:

* `IsUniformAveragingFrame.exists_norm_inv_multiscaleOperatorW_on_conjTranspose_le_cell`:
  `‖(G′ D* J)(x)‖ ≤ B ℓ(x) e^{-δ ρ_c(x)} H`, `B`, `δ`, `ϱ₀` chosen from `ι`, the colours, `L`,
  `a₀ ≤ a₁` and `γ` before the torus, the depth, the domains, the contour choice, the field, the
  weights, the Dirichlet set and the source.

* `IsUniformAveragingFrame.exists_norm_inv_multiscaleOperatorW_balabanCellWeight_le_cell`: the same
  at the cell weights `balabanCellWeight a` of the couplings of T. Bałaban, CMP 99 (1985), 389,
  (3.24), for a family uniformly averaging at `a (1 - L⁻²)` (`balabanCellWeight_mem_Icc`).

Only the conclusion `IsCellAverage` of the family is read; no statement at a constant coupling
is used, so the weights may vary from cell to cell.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge

open Multiscale

variable {ι G B κ : Type*} [Fintype ι] [LinearOrder ι] [Group G] [CStarAlgebra B] [Fintype κ]
  [DecidableEq κ] {L : ℕ}

/-- **The rough-divergence bound of `G′ D*` at cell weights, for every uniformly averaging frame
family**: if `Φ` is uniformly averaging at `(M₀, a₀, γ, ε₁, ϱ₁, C₀)` with `a₀ ≥ 0`, `γ > 0`, then
for `a₁ ≥ a₀` there are `Bc ≥ 0`, `δ > 0` and `ϱ₀` such that on every tower torus with `M₀ ≤ L N`,
for every depth `k ≤ K`, multiscale geometry separated by `ϱ ≥ max ϱ₀ ϱ₁`, axial order, contour
choice and field whose plaquettes are within `ε ℓ(p)^{-2}` of `1` (`ε ≤ ε₁`), every cell weights
`cellWeight a₀ ≤ W ≤ cellWeight a₁`, Dirichlet set `S`, cell of a corner `c` and bond field `J` read
only on bonds whose initial site lies in that cell with `‖J_b‖ ≤ H`, the extension by `0` of
`A_S⁻¹ (D P_S)ᴴ J` (`A_S` the principal submatrix on `S` of `multiscaleOperatorW` of the kernel of
`Φ` at the represented field `ρ ∘ φ ∘ U`) is at most `Bc ℓ(x) e^{-δ ρ_c(x)} H` at every site `x`
(`Multiscale.exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell`
with the family's `IsCellAverage`). -/
theorem IsUniformAveragingFrame.exists_norm_inv_multiscaleOperatorW_on_conjTranspose_le_cell
    [NeZero L] {φ : G →* unitary B}
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {a₀ γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    (hΦ : IsUniformAveragingFrame L M₀ φ ρ a₀ γ ε₁ ϱ₁ C₀ Φ) (ha₀ : 0 ≤ a₀) (hγ : 0 < γ)
    {a₁ : ℝ} (ha₀₁ : a₀ ≤ a₁) :
    ∃ Bc δ ϱ₀ : ℝ, 0 ≤ Bc ∧ 0 < δ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ → ϱ₁ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ W : (ι → ZMod (towerSize L N K)) → ℝ, (∀ c, cellWeight L k Ω a₀ c ≤ W c) →
        (∀ c, W c ≤ cellWeight L k Ω a₁ c) →
      ∀ (S : Finset (ι → ZMod (towerSize L N K))) (c : ι → ZMod (towerSize L N K))
        (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
        (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
        (∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c) → (∀ b, ‖euclideanField J b‖ ≤ H) →
      ∀ x : ι → ZMod (towerSize L N K),
        ‖euclideanField (Function.extend Subtype.val
          (((multiscaleOperatorW (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x)) W).submatrix
              Subtype.val Subtype.val :
            Matrix {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S}
              {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
            (((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
          Bc * layerScale L k Ω x *
            Real.exp (-(δ * infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC
              x)) * H := by
  obtain ⟨Bc, δ, ϱ₀, hB, hδ, hmain⟩ :=
    exists_norm_extend_inv_multiscaleOperatorW_on_conjTranspose_le_cell ι κ L ha₀ ha₀₁ hγ
  refine ⟨Bc, δ, ϱ₀, hB, hδ, ?_⟩
  intro N K _ k Ω hgeom hkK hM₀ ϱ hϱ₀ hϱ₁ hsep o ho ho' F hF U ε hε hε' hU W hW₀ hW₁ S c hC J H
    hH hJc hJH x
  have hsep₁ : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ₁ * (L : ℝ) ^ j <
      (SimpleGraph.addCayley (Set.range fun μ : ι ↦
        (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y :=
    fun j hj hjk x hx y hy ↦
      (mul_le_mul_of_nonneg_right hϱ₁ (by positivity)).trans_lt (hsep j hj hjk x hx y hy)
  exact hmain (towerSize L N K) k Ω ϱ hgeom hϱ₀ hsep _ _
    (hΦ N K k Ω hgeom hkK hM₀ hsep₁ o ho ho' F hF U ε hε hε' hU).2 W hW₀ hW₁ S c hC J H hH hJc hJH x

/-- **The rough-divergence bound of `G′ D*` at Bałaban's cell weights, for every uniformly averaging
frame family**: the weights `balabanCellWeight a` (the couplings `a_j` of the cells of layer `j` of
T. Bałaban, CMP 99 (1985), 389, (3.24)) lie between `cellWeight (a (1 - L⁻²))` and `cellWeight a`
(`balabanCellWeight_mem_Icc`), so for a family uniformly averaging at `a (1 - L⁻²)`,
`IsUniformAveragingFrame.exists_norm_inv_multiscaleOperatorW_on_conjTranspose_le_cell` at
`a₀ = a (1 - L⁻²)`, `a₁ = a` gives `‖(G′ D* J)(x)‖ ≤ Bc ℓ(x) e^{-δ ρ_c(x)} H` for the operator
`multiscaleOperatorW … (balabanCellWeight a)` of (3.24), with `Bc`, `δ`, `ϱ₀` chosen before the
torus, the depth, the domains, the field, the Dirichlet set and the source. -/
theorem IsUniformAveragingFrame.exists_norm_inv_multiscaleOperatorW_balabanCellWeight_le_cell
    [NeZero L] {φ : G →* unitary B}
    {ρ : unitary B →* unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)}
    {M₀ : ℕ} {γ ε₁ ϱ₁ C₀ : ℝ}
    {Φ : (N K : ℕ) → ((ι → ℤ) → Finset (List (ι × Bool))) →
      (LatticeLink (ι → ZMod (towerSize L N K)) ι → G) → ℕ →
      (ι → ZMod (towerSize L N K)) → EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ}
    {a : ℝ} (hΦ : IsUniformAveragingFrame L M₀ φ ρ (a * (1 - 1 / (L : ℝ) ^ 2)) γ ε₁ ϱ₁ C₀ Φ)
    (ha : 0 < a) (hγ : 0 < γ) :
    ∃ Bc δ ϱ₀ : ℝ, 0 ≤ Bc ∧ 0 < δ ∧
      ∀ (N K : ℕ) [NeZero N] (k : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsMultiscaleGeometry L k Ω → k ≤ K → M₀ ≤ L * N → ∀ ϱ : ℝ, ϱ₀ ≤ ϱ → ϱ₁ ≤ ϱ →
      (∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ * (L : ℝ) ^ j <
        (SimpleGraph.addCayley (Set.range fun μ : ι ↦
          (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y) →
      ∀ (o : List ι), o.Nodup → (∀ μ, μ ∈ o) →
      ∀ F : (ι → ℤ) → Finset (List (ι × Bool)), IsContourChoice F →
      ∀ (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → G) (ε : ℝ), 0 ≤ ε → ε ≤ ε₁ →
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        ‖((φ (plaquetteHolonomy (Pi.single · 1) U p) : unitary B) : B) - 1‖ ≤
          ε / layerScale L k Ω p.site ^ 2) →
      ∀ (S : Finset (ι → ZMod (towerSize L N K))) (c : ι → ZMod (towerSize L N K))
        (hC : (univ.filter fun z ↦ layerCorner L k Ω z = c).Nonempty)
        (J : ((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ) (H : ℝ), 0 ≤ H →
        (∀ b, J b ≠ 0 → layerCorner L k Ω b.1.1 = c) → (∀ b, ‖euclideanField J b‖ ≤ H) →
      ∀ x : ι → ZMod (towerSize L N K),
        ‖euclideanField (Function.extend Subtype.val
          (((multiscaleOperatorW (fun l ↦ ρ (φ (U l)))
              (cellKernelMatrix L k Ω (fun c x ↦ Φ N K F U (layer k Ω c) x))
              (balabanCellWeight L k Ω a)).submatrix
              Subtype.val Subtype.val :
            Matrix {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S}
              {x : (ι → ZMod (towerSize L N K)) × κ // x.1 ∈ S} ℂ)⁻¹ *ᵥ
            (((torusDiffMatrix (fun l ↦ ρ (φ (U l)))).submatrix id Subtype.val)ᴴ *ᵥ J)) 0) x‖ ≤
          Bc * layerScale L k Ω x *
            Real.exp (-(δ * infLayerDist L k Ω (univ.filter fun z ↦ layerCorner L k Ω z = c) hC
              x)) * H := by
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL)
  have ha₀ : 0 ≤ a * (1 - 1 / (L : ℝ) ^ 2) :=
    mul_nonneg ha.le (sub_nonneg.2 ((div_le_one (by positivity)).2 hL2))
  have ha₀₁ : a * (1 - 1 / (L : ℝ) ^ 2) ≤ a :=
    mul_le_of_le_one_right ha.le (sub_le_self _ (by positivity))
  obtain ⟨Bc, δ, ϱ₀, hB, hδ, hmain⟩ :=
    hΦ.exists_norm_inv_multiscaleOperatorW_on_conjTranspose_le_cell ha₀ hγ ha₀₁
  refine ⟨Bc, δ, ϱ₀, hB, hδ, ?_⟩
  intro N K _ k Ω hgeom hkK hM₀ ϱ hϱ₀ hϱ₁ hsep o ho ho' F hF U ε hε hε' hU S c hC J H hH hJc hJH x
  exact hmain N K k Ω hgeom hkK hM₀ ϱ hϱ₀ hϱ₁ hsep o ho ho' F hF U ε hε hε' hU
    (balabanCellWeight L k Ω a) (fun c ↦ (balabanCellWeight_mem_Icc ha hL c).1)
    (fun c ↦ (balabanCellWeight_mem_Icc ha hL c).2) S c hC J H hH hJc hJH x

end LatticeGauge

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_inv_multiscaleOperatorW_on_conjTranspose_le_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_inv_multiscaleOperatorW_on_conjTranspose_le_cell

/-- info:
'LatticeGauge.IsUniformAveragingFrame.exists_norm_inv_multiscaleOperatorW_balabanCellWeight_le_cell'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsUniformAveragingFrame.exists_norm_inv_multiscaleOperatorW_balabanCellWeight_le_cell
