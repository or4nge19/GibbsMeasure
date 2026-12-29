/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.WeakenedPrimitiveGauge
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineDomain
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedHolomorphic

/-!
# The fermion link field of a holomorphically moving photon connection

NLM1 §5.1–5.2: the first localization evaluates the local Dirac primitives at the total
connection `B + t Z(s')`, `B = A + 𝒞`, with the weakened photon field `Z(s')` of
eq:rgnl-weakened-photon. The photon connections live on the links `LatticeLink X ι` of the fine
torus, the chamber operators on the `1`-cells `CubicalCell X ι 1`; the two are the same set
(`LatticeLink.equivCubicalCell`), and the fermion link field of a link connection `A` is
`expLinkC q (A ∘ equivCubicalCell.symm)`, with the phases `expPhaseC q τ` of a linear phase map
`τ`.

The link field and the phases of a holomorphically moving connection are holomorphic
(`AffineSignedPerm.differentiableOn_expLinkC_apply`, `differentiableOn_coe_expPhaseC_apply`, in
`ChamberDirac/WeakenedPrimitiveGauge`), so the cell connection below feeds
`exists_weakenedFamiliesC_spec_of_gauge`.

* `AbelianGauge.differentiable_cellConnection_weakenedFluctuation`: the cell connection
  `(A₀ + Z(σ e)) ∘ equivCubicalCell.symm` of a fixed connection plus the weakened photon field at
  holomorphically moving parameters is holomorphic in `e`; on the slice `e = t`,
  `σ t = update s i t`, this gives the separate holomorphy of the first families in the
  weakening parameters required by `weightedCoeffNorm_firstActivity_le`.

## References

* NLM1 (*The nonlinear renormalization step*), §5.1 (eq:rgnl-weakened-photon, the regularity
  paragraph after Proposition 5.1) and §5.2 (eq:rgnl-G1).
-/

@[expose] public section

noncomputable section

open Finset Matrix

namespace AbelianGauge

variable {M : ℕ}

open LatticeGauge LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] {n L N M K M' K' : ℕ} [NeZero n] [NeZero L] [NeZero N] [NeZero K]
  [NeZero K'] {κ : Type*} [Fintype κ]

/-- **The cell connection of a fixed connection plus the weakened photon field is holomorphic
in the weakening parameters** (NLM1 §5.1: "compositions at `B + t Z(s')` have the stated
regularity"): for `A₀` on the links of the fine torus and parameters `σ e`, `σ' e` moving
holomorphically, each cell coordinate of `(A₀ + 𝒵(σ e, σ' e) v) ∘ equivCubicalCell.symm` is
holomorphic in `e`. -/
theorem differentiable_cellConnection_weakenedFluctuation (k : ℕ)
    (b : OrthonormalBasis κ ℝ (blockAxialKernel ι L))
    (A₀ : LatticeLink (ι → ZMod (n * (L * N))) ι → ℂ) {σ : E → (ι → ZMod K) → ℂ}
    {σ' : E → (ι → ZMod K') → ℂ} (hσ : Differentiable ℂ σ) (hσ' : Differentiable ℂ σ')
    (v : (ι → ZMod N) × κ ⊕ NoncentralFace ι L N → ℂ)
    (c : CubicalCell (ι → ZMod (n * (L * N))) ι 1) :
    Differentiable ℂ fun e ↦ (A₀ + weakenedFluctuation n L M K M' K' k b (σ e) (σ' e) *ᵥ v)
      (LatticeLink.equivCubicalCell.symm c) := by
  simp only [Pi.add_apply]
  exact (differentiable_const _).add
    (differentiable_weakenedFluctuation_mulVec_apply k b hσ hσ' v _)

omit [NeZero n] [NeZero N] in
/-- **The real reference of the split domain along a contour** (NLM1 §5.1, the contour of
Proposition 5.1 read by FBM1's local gauges): for `A ∈ R̃_k^-` (the split domain, global bounds
`t_i`, local real bounds `u_i`), `n |C| ≤ t_C` and `n |Z| ≤ t_Z`, the real-gauge part `A₀` of `A`
is within `u₁ / n` of the gradient of a real potential on every enlarged cube (`enlargedCube`),
and for every `C`, `Z` with `n |C| ≤ t_C`, `n |Z| ≤ t_Z`, every `A + C + t Z`
with `|t| ≤ r` is within `(t₁ + t_C + r t_Z) / n` of `A₀`. With `A₀` fixed along the whole contour
and for all fields `C`, `Z`, these are the data `θ₀ = u₁ / n`, `θ₁ = (t₁ + t_C + r t_Z) / n` of
`exists_weakenedFamiliesC_spec_of_gauge`. -/
theorem _root_.LatticeGauge.Abelian.IsSplitGaugeRegular.exists_reference
    {R θ t₁ t₂ t₃ u₁ u₂ u₃ : ℝ} {A : LatticeLink (ι → ZMod (n * N)) ι → ℂ}
    (hA : IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ A) :
    ∃ A₀ : LatticeLink (ι → ZMod (n * N)) ι → ℝ,
      (∀ z₀ : ι → ZMod N, ∃ ν : (ι → ZMod (n * N)) → ℝ, ∀ y ∈ enlargedCube n N M z₀ R, ∀ μ,
        y + Pi.single μ 1 ∈ enlargedCube n N M z₀ R →
        (n : ℝ) * |A₀ ⟨y, μ⟩ - (ν (y + Pi.single μ 1) - ν y)| ≤ u₁) ∧
      ∀ {tC tZ : ℝ} {C Z : LatticeLink (ι → ZMod (n * N)) ι → ℂ},
        (∀ l, (n : ℝ) * ‖C l‖ ≤ tC) → (∀ l, (n : ℝ) * ‖Z l‖ ≤ tZ) → ∀ (t : ℂ) (r : ℝ), ‖t‖ ≤ r →
        ∀ l, (n : ℝ) * ‖(A + C + t • Z) l - A₀ l‖ ≤ t₁ + tC + r * tZ := by
  obtain ⟨B₀, B₁, rfl, hre, hB₁, h₀⟩ := hA
  have hB : ∀ l, (((B₀ l).re : ℝ) : ℂ) = B₀ l := fun l ↦ Complex.ext rfl (by simp [hre l])
  refine ⟨fun l ↦ (B₀ l).re, fun z₀ ↦ ?_, fun {tC tZ C Z} hC hZ t r ht l ↦ ?_⟩
  · obtain ⟨ν, hν⟩ := h₀ z₀
    refine ⟨ν, fun y hy μ hyμ ↦ ?_⟩
    have h : (n : ℝ) * ‖B₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) ν ⟨y, μ⟩ : ℂ)‖ ≤ u₁ :=
      hν.1 y hy μ hyμ
    have e : B₀ ⟨y, μ⟩ - (gradient (Pi.single · 1) ν ⟨y, μ⟩ : ℂ) =
        (((B₀ ⟨y, μ⟩).re - (ν (y + Pi.single μ 1) - ν y) : ℝ) : ℂ) := by
      rw [← hB ⟨y, μ⟩]
      simp only [gradient_apply, LatticeLink.target, Complex.ofReal_re]
      push_cast
      ring
    rwa [e, Complex.norm_real, Real.norm_eq_abs] at h
  · have e : (B₀ + B₁ + C + t • Z) l - ((B₀ l).re : ℂ) = B₁ l + C l + t * Z l := by
      rw [hB l]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [e]
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (n : ℝ) * ‖B₁ l‖ ≤ t₁ := hB₁.1 l.site (Set.mem_univ _) l.dir (Set.mem_univ _)
    calc (n : ℝ) * ‖B₁ l + C l + t * Z l‖ ≤ n * (‖B₁ l‖ + ‖C l‖ + ‖t‖ * ‖Z l‖) := by
          rw [← norm_mul]
          exact mul_le_mul_of_nonneg_left norm_add₃_le hn
      _ = n * ‖B₁ l‖ + n * ‖C l‖ + ‖t‖ * (n * ‖Z l‖) := by ring
      _ ≤ t₁ + tC + r * tZ := add_le_add (add_le_add h1 (hC l))
          (mul_le_mul ht (hZ l) (by positivity) ((norm_nonneg t).trans ht))

/-- **The blocks met by an enlarged parametrix cube lie in one ball of blocks**: on the torus of
side `n N = s_c K`, a site `x` within `ℓ` of a site `x'` of the enlarged cube `W_k` of the cube `k`
(the sites of the neighbouring cubes `□_k^{~1}`, within `s_c + ⌊s_c/2⌋` of its centre) lies in
the ball of blocks of side `n`, of radius `R ≥ (3 s_c / 2 + ℓ + n + 1) / n`, about the block of
the centre `s_c k + ⌊s_c/2⌋`. -/
theorem mem_torusBlockBall_cubeCorner {d sc K : ℕ} {k : Fin (d + 1) → ZMod K}
    {x x' : Fin (d + 1) → ZMod (n * N)} {ℓ R : ℝ} (hNK : sc * K = n * N)
    (hx' : x' ∈ cubeSites sc K (cubeNeighbours k)) (hxx' : torusDist x x' ≤ ℓ)
    (hR : (3 * sc / 2 + ℓ + n + 1) / n ≤ R) :
    x ∈ torusBlockBall n N (torusBlockIndex n N fun σ ↦
      cubeCorner sc (n * N) (k σ) + ((sc / 2 : ℕ) : ZMod (n * N))) R := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hℓ : 0 ≤ ℓ := le_trans (by rw [torusDist]; positivity) hxx'
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  simp only [torusBlockBall, Set.mem_ofPred_eq]
  refine (pi_norm_le_iff_of_nonneg hR0).2 fun σ ↦ ?_
  set c : Fin (d + 1) → ZMod (n * N) := fun σ ↦
    cubeCorner sc (n * N) (k σ) + ((sc / 2 : ℕ) : ZMod (n * N)) with hc
  have h1 := mul_natAbs_valMinAbs_torusBlockIndex_sub_le x c σ
  have h2 : (x σ - c σ).valMinAbs.natAbs ≤
      (x σ - x' σ).valMinAbs.natAbs + (x' σ - c σ).valMinAbs.natAbs := by
    have h := (ZMod.natAbs_valMinAbs_add_le (x σ - x' σ) (x' σ - c σ)).trans
      (Int.natAbs_add_le _ _)
    rwa [sub_add_sub_cancel] at h
  have h3 : ((x σ - x' σ).valMinAbs.natAbs : ℝ) ≤ ℓ :=
    (single_le_sum (f := fun ν ↦ ((x ν - x' ν).valMinAbs.natAbs : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ σ)).trans hxx'
  have h4 : (x' σ - c σ).valMinAbs.natAbs ≤ sc + sc / 2 :=
    circleDist_sub_le_of_mem_cubeSites_cubeNeighbours hNK hx' σ
  have h5 : n * (torusBlockIndex n N x σ - torusBlockIndex n N c σ).valMinAbs.natAbs ≤
      (x σ - c σ).valMinAbs.natAbs + n := h1.trans (by omega)
  have h6 := (Nat.cast_le (α := ℝ)).2 h5
  have h7 := (Nat.cast_le (α := ℝ)).2 h2
  have h8 : ((x' σ - c σ).valMinAbs.natAbs : ℝ) ≤ sc + ((sc / 2 : ℕ) : ℝ) := by exact_mod_cast h4
  have h9 : (sc : ℝ) + ((sc / 2 : ℕ) : ℝ) ≤ 3 * sc / 2 := by
    have h := (Nat.cast_le (α := ℝ)).2 (Nat.mul_div_le sc 2)
    push_cast at h
    linarith
  push_cast at h6 h7
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  refine le_trans ?_ hR
  rw [le_div_iff₀ hn]
  linarith

/-- The upper neighbour `x + e_μ` of a site within `ℓ` of an enlarged `s_c`-cube lies in the same
ball of blocks (`mem_torusBlockBall_cubeCorner`; the neighbour is within `3 s_c / 2 + ℓ + 1` of
the centre). -/
theorem add_single_mem_torusBlockBall_cubeCorner {d sc K : ℕ} {k : Fin (d + 1) → ZMod K}
    {x x' : Fin (d + 1) → ZMod (n * N)} {ℓ R : ℝ} (hNK : sc * K = n * N)
    (hx' : x' ∈ cubeSites sc K (cubeNeighbours k)) (hxx' : torusDist x x' ≤ ℓ)
    (hR : (3 * sc / 2 + ℓ + n + 1) / n ≤ R) (μ : Fin (d + 1)) :
    x + Pi.single μ 1 ∈
      torusBlockBall n N (torusBlockIndex n N fun σ ↦
        cubeCorner sc (n * N) (k σ) + ((sc / 2 : ℕ) : ZMod (n * N))) R := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  have hℓ : 0 ≤ ℓ := le_trans (by rw [torusDist]; positivity) hxx'
  have hR0 : 0 ≤ R := le_trans (by positivity) hR
  simp only [torusBlockBall, Set.mem_ofPred_eq]
  refine (pi_norm_le_iff_of_nonneg hR0).2 fun σ ↦ ?_
  set c : Fin (d + 1) → ZMod (n * N) := fun σ ↦
    cubeCorner sc (n * N) (k σ) + ((sc / 2 : ℕ) : ZMod (n * N)) with hc
  have h1 := mul_natAbs_valMinAbs_torusBlockIndex_sub_le (x + Pi.single μ 1) c σ
  have he : ((Pi.single μ 1 : Fin (d + 1) → ZMod (n * N)) σ).valMinAbs.natAbs ≤ 1 := by
    rw [ZMod.valMinAbs_natAbs_eq_min]
    refine (min_le_left _ _).trans ?_
    rcases eq_or_ne σ μ with rfl | hσ
    · rw [Pi.single_eq_same, ZMod.val_one_eq_one_mod]
      exact Nat.mod_le _ _
    · rw [Pi.single_eq_of_ne hσ, ZMod.val_zero]
      exact zero_le_one
  have h2 : ((x + Pi.single μ 1 : Fin (d + 1) → ZMod (n * N)) σ - c σ).valMinAbs.natAbs ≤
      (x σ - x' σ).valMinAbs.natAbs + 1 + (x' σ - c σ).valMinAbs.natAbs := by
    have e : (x + Pi.single μ 1 : Fin (d + 1) → ZMod (n * N)) σ - c σ =
        ((x σ - x' σ) + (Pi.single μ 1 : Fin (d + 1) → ZMod (n * N)) σ) + (x' σ - c σ) := by
      rw [Pi.add_apply]; ring
    rw [e]
    have hA := (ZMod.natAbs_valMinAbs_add_le ((x σ - x' σ) +
      (Pi.single μ 1 : Fin (d + 1) → ZMod (n * N)) σ) (x' σ - c σ)).trans (Int.natAbs_add_le _ _)
    have hB := (ZMod.natAbs_valMinAbs_add_le (x σ - x' σ)
      ((Pi.single μ 1 : Fin (d + 1) → ZMod (n * N)) σ)).trans (Int.natAbs_add_le _ _)
    omega
  have h3 : ((x σ - x' σ).valMinAbs.natAbs : ℝ) ≤ ℓ :=
    (single_le_sum (f := fun ν ↦ ((x ν - x' ν).valMinAbs.natAbs : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (mem_univ σ)).trans hxx'
  have h4 : (x' σ - c σ).valMinAbs.natAbs ≤ sc + sc / 2 :=
    circleDist_sub_le_of_mem_cubeSites_cubeNeighbours hNK hx' σ
  have h5 : n * (torusBlockIndex n N (x + Pi.single μ 1) σ -
      torusBlockIndex n N c σ).valMinAbs.natAbs ≤
        (x σ - x' σ).valMinAbs.natAbs + (sc + sc / 2) + 1 + n :=
    h1.trans (by omega)
  have h6 := (Nat.cast_le (α := ℝ)).2 h5
  have h9 : (sc : ℝ) + ((sc / 2 : ℕ) : ℝ) ≤ 3 * sc / 2 := by
    have h := (Nat.cast_le (α := ℝ)).2 (Nat.mul_div_le sc 2)
    push_cast at h
    linarith
  push_cast at h6
  rw [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  refine le_trans ?_ hR
  rw [le_div_iff₀ hn]
  linarith

/-- **The fermion reference data of the contour** (NLM1 §5.1–5.2 with FBM1's local gauges): for
`A ∈ R̃_k^-` (split domain) with the `M`-cubes enlarged by `R ≥ (3 sc / 2 + ℓ + n + 1) / n` blocks
(the ball of blocks of radius `R` about the centre block lies in its enlarged cube),
there are a real
cell connection `A₀` and potentials `ν_k` on the cubes with
* `|A₀ - dν_k| ≤ u₁ / n` on the links based within `ℓ` of the enlarged cube of `k` (in particular
  on the links based in the blocks of diameter at most `ℓ` meeting it, and on the paths of the
  short pairs of length at most `ℓ` starting in it);
* for all `C`, `Z` with `n |C| ≤ t_C`, `n |Z| ≤ t_Z`:
  `|(A + C + t Z) - A₀| ≤ (t₁ + t_C + r t_Z) / n` for `|t| ≤ r`, on every cell (the cell field
  of a link field `B` is `B ∘ equivCubicalCell.symm`);
* `t ↦ (A + C + t Z)` holomorphic on every cell.
These are the hypotheses `hA₀`, `hAU`, `hAd` of
`AffineSignedPerm.exists_weakenedFamiliesC_spec_of_gauge` on `U = ball 0 r`, with one reference for
all fields `C`, `Z`. -/
theorem _root_.LatticeGauge.Abelian.IsSplitGaugeRegular.exists_cellReference {d sc K : ℕ}
    {R θ t₁ t₂ t₃ u₁ u₂ u₃ ℓ : ℝ} {A : LatticeLink (Fin (d + 1) → ZMod (n * N)) (Fin (d + 1)) → ℂ}
    (hA : IsSplitGaugeRegular n N M R θ t₁ t₂ t₃ u₁ u₂ u₃ A) (hM : 0 < M)
    (hNK : sc * K = n * N) (hR : (3 * sc / 2 + ℓ + n + 1) / n ≤ R)
    (p : (Fin (d + 1) → ℤ) →+ (Fin (d + 1) → ZMod (n * N)))
    (hp : ∀ μ, p (Pi.single μ 1) = Pi.single μ 1) :
    ∃ (A₀ : CubicalCell (Fin (d + 1) → ZMod (n * N)) (Fin (d + 1)) 1 → ℝ)
      (ν : (Fin (d + 1) → ZMod K) → (Fin (d + 1) → ZMod (n * N)) → ℝ),
      (∀ k x μ, (∃ x', torusDist x x' ≤ ℓ ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (CubicalCell.linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤
          u₁ / n) ∧
      (∀ {tC tZ : ℝ} {C Z : LatticeLink (Fin (d + 1) → ZMod (n * N)) (Fin (d + 1)) → ℂ},
        (∀ l, (n : ℝ) * ‖C l‖ ≤ tC) → (∀ l, (n : ℝ) * ‖Z l‖ ≤ tZ) →
        ∀ (t : ℂ) (r : ℝ), ‖t‖ ≤ r → ∀ c,
          ‖(A + C + t • Z) (LatticeLink.equivCubicalCell.symm c) - A₀ c‖ ≤
            (t₁ + tC + r * tZ) / n) ∧
      ∀ (C Z : LatticeLink (Fin (d + 1) → ZMod (n * N)) (Fin (d + 1)) → ℂ) c,
        Differentiable ℂ fun t : ℂ ↦ (A + C + t • Z) (LatticeLink.equivCubicalCell.symm c) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast NeZero.pos n
  obtain ⟨A₀, hgauge, hnear⟩ := hA.exists_reference
  choose ν hν using hgauge
  refine ⟨fun c ↦ A₀ (LatticeLink.equivCubicalCell.symm c),
    fun k ↦ ν (torusBlockIndex n N fun σ ↦
      cubeCorner sc (n * N) (k σ) + ((sc / 2 : ℕ) : ZMod (n * N))),
    fun k x μ ⟨x', hxx', hx'⟩ ↦ ?_, fun hC hZ t r ht c ↦ ?_, fun C Z c ↦ ?_⟩
  · have h := hν _ x (torusBlockBall_subset_enlargedCube hM _
      (mem_torusBlockBall_cubeCorner hNK hx' hxx' hR)) μ (torusBlockBall_subset_enlargedCube hM _
      (add_single_mem_torusBlockBall_cubeCorner hNK hx' hxx' hR μ))
    have e : LatticeLink.equivCubicalCell.symm (CubicalCell.linkEquiv (x, μ)) =
        (⟨x, μ⟩ : LatticeLink (Fin (d + 1) → ZMod (n * N)) (Fin (d + 1))) := by
      rw [Equiv.symm_apply_eq, LatticeLink.equivCubicalCell_apply]
    simp only [e, hp]
    rw [le_div_iff₀ hn, mul_comm]
    exact h
  · rw [le_div_iff₀ hn, mul_comm]
    exact hnear hC hZ t r ht _
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact (differentiable_const _).add (differentiable_id.mul_const _)

end AbelianGauge
