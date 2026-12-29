/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CoarseTransport
public import GibbsMeasure.Model.ChamberDirac.WeakenedPrimitiveGauge
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineDomain
public import GibbsMeasure.Model.AbelianGauge.Renormalization.PolymerGeometry
public import GibbsMeasure.Model.LatticeGauge.LargeField.CellTower

/-!
# The local determinant expansion on the total-connection domain

FBM1's model domain `G̃_k` (FBM1.tex l.256; QED3.tex 31a47c5 l.7215–7218: `A = A₀ + A₁`, `A₀` real,
`‖A₁‖_∞ < e_k^{-1+ε}`, and on every `11 M` enlargement of an `M`-cube `A₀ = B₀ + dλ` with `B₀, λ`
real and `‖B₀‖_∞ < e_k^{-1+ε}`) is the carrier's `IsLocallyGaugeBounded ℓ₁ N M (5 M) t`
(`Abelian/LineDomain`, the total-connection domain with closed bounds; NLM1's and QED3's notation
entry: the domain of the inverses is identical to `G̃_k` of the propagator construction), on the
fine torus `(ℤ/ℓ₁ N)^ι` with `ℓ₁ = L^{k₀}` sites per unit block (a fine field carries `ℓ₁⁻¹` times
the physical field).

* `IsLocallyGaugeBounded.exists_abs_sub_gradient_le`: **the reduction of `G̃_k` to the local
  gauges** — on the cubes of side `sc = ℓ₁ M` (corners on the multiples of `sc`) a connection of
  the domain with enlargement `R ≥ 2 M + L` has a real part `A₀` within `t / ℓ₁` of `A` and, for
  every cube `k`, a real potential `ν_k` with `|A₀ - dν_k| ≤ t / ℓ₁` on every link based at a site
  of an `L`-block (of side `L ℓ₁`) meeting the three cubes around `k`. These are the hypotheses
  `hA₀`, `hA` of the local-gauge forms of FBM1 Proposition 6.1
  (`exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_of_gauge`,
  `exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_coarseTransportMap`) at
  `θ₀ = θ₁ = t / ℓ₁`. The anchor of cube `k` is its corner block `M k`; the sites in question have
  blocks within sup distance `2 M + L - 2` of it, their forward neighbours within `2 M + L - 1`
  (`natAbs_valMinAbs_div_sub_mul_add_two_le`).
* `exists_coarseDetC_eq_exp_sum_localDeterminantC_of_isLocallyGaugeBounded`: **the first identity
  of FBM1 eq:local-determinant-quotient on `G̃_k`**, `δZ_{k₀}(A) = e^{c_k^d n_k + ∑_Z Ẽ_{k₀}(Z, A)}`
  for `A` in the domain with enlargement `5 M` (FBM1's `11 M` enlargements), under the smallness
  conditions of the local-gauge form at `θ₀ = θ₁ = t / ℓ₁`.
* `exists_chargeCeiling_coarseDetC_eq_exp_sum_localDeterminantC`: **the same identity at FBM1's
  parameters** — a charge ceiling `ē₀ > 0` and a threshold `M₀` for `M`, fixed before `k₀` and
  `M` (QED3.tex 31a47c5 l.6251–6252, `eq:constants-M`), such that the identity holds on `G̃_k`
  with bound `t = e^{-1+ε}` at `q = e` for every `k₀`, `M ≥ M₀` and `0 < e ≤ ē₀`.
* `exists_analyticOnNhd_localDeterminantC_of_gauge`: **the reduction of the analyticity and the
  activity bound of FBM1 Proposition 6.1 to the local gauges** — near a real connection `A₀`
  within `θ₀` of local pure gauges, `Ẽ(Z, ·)` is analytic on the open set `|A - A₀| < θ₁` and
  bounded there with the compressed penalty pieces bounded by `q₀ = e (1 + |s|) / (ℓ₁^{n+1} |G|)`
  (`|G|` signed permutations; `norm_blockLiftUnits_mul_mul_blockAverageUnits_apply_le` keeps the
  `1 / |block|` of `𝒬`, `norm_blockMeanUnits_one_apply_le`, `norm_penaltyPiece_one_apply_le`); at
  FBM1's objects (transported coarse mean, depth `k₀`)
  `exists_analyticOnNhd_localDeterminantC_coarseTransportMap_of_gauge`.
* `exists_chargeCeiling_analyticAt_localDeterminantC`: **reduction of FBM1 Proposition 6.1
  (analyticity and the activity bound of `Ẽ`) on `G̃_k`** (carrier constants, periodic boundary;
  NOT the source statement), with the
  bound `2π b e (1 + |s|) (#rows(Z) / (ℓ₁^{n+1} |G|)) 2^(n+4) r^{K_c} C r^{-#Z}`; `G̃_k` is closed
  under `A ↦ -A`, `A ↦ Ā` (`IsLocallyGaugeBounded.neg`, `IsLocallyGaugeBounded.star`), which
  gives the `E^d` form in `exists_chargeCeiling_norm_localDeterminantC_le_exp_size`.
* `localDeterminantC_coarseTransportMap_gauge`,
  `symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge`: **FBM1 Proposition 6.1, gauge
  invariance of `Ẽ` and `E^d` at FBM1's objects** — the `L`-block projection of the transported
  coarse mean moves with `A ↦ A - dλ` by a coarse diagonal (`coarseTransportMap_gradient`,
  `localDeterminantC_gauge_conj`), for every complex `A`.
* `exists_chargeCeiling_norm_localDeterminantC_le_exp_size`: **reduction of FBM1 Proposition 6.1
  to the bound** `|Ẽ_k(X, A)|, |E^d_k(X, A)| ≤ C_d M³ e^{-(κ+1) d_M(X)}` and analyticity on `G̃_k`
  (dimension three, FBM1's polymers: parameter cubes `X'_k = □_k^{~1}`, face-connected `X`, size
  `d_M`), from the row count `card_blockedRowSupport_cubeNeighbours_le`
  (`#rows(X) ≤ sc^{n+1} |X|_M |G| |s|`) and the arithmetic
  `le_mul_pow_mul_exp_neg_of_card_rows_le`; `C_d = 2^7 π b e (1 + |s|) |s| e^{27(κ+2)} C` with the
  walk constant `C` in place of the printed `16 c_X C_w max{…}`;
  `exists_chargeCeiling_norm_localDeterminantC_le_printed` puts it in the printed-numeral form
  with the carrier factor `C_w* = 2^6 e^{27(κ+2)} C`.

From `exists_analyticOnNhd_localDeterminantC_of_gauge` on, the constant tuples are uniform in the
penalty coefficient `b ∈ [b₀, b₁]`, quantified after them (FBM1's running `b_k ∈ [1 - L⁻¹, 1]`,
QED3.tex 31a47c5 l.6893–6895); the charge ceilings are those of `b₁`.

## References

* FBM1: *Chamber fermion locality and local integration*, §1 (the domain `G̃_k`), §6,
  Proposition 6.1; QED3.tex 31a47c5 l.7205–7226 and `prop:local-determinant-expansion`.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell EuclideanSpace

namespace LatticeGauge.Abelian

/-- **The blocks of the sites over the three cubes around `k` are near the corner block `M k`**:
for the blocks `b = ⌊a / ℓ₁⌋`, `b' = ⌊a' / ℓ₁⌋` of side `ℓ₁` in the same `L`-block
(`⌊b / L⌋ = ⌊b' / L⌋`), with the cube `⌊b' / M⌋` of `b'` one of `k - 1, k, k + 1` modulo `K`
(`M K = L N'`), `b` is within periodic distance `2 M + L - 2` of `M k` on `ℤ/L N'`. -/
theorem natAbs_valMinAbs_div_sub_mul_add_two_le {ℓ₁ L N' M K : ℕ} [NeZero L] [NeZero N']
    [NeZero K] (hMK : M * K = L * N') {a a' : ℕ} {k : ZMod K}
    (hb : a / ℓ₁ / L = a' / ℓ₁ / L)
    (hk : ((a' / ℓ₁ / M : ℕ) : ZMod K) ∈ ({k - 1, k, k + 1} : Finset (ZMod K))) :
    (((a / ℓ₁ : ℕ) : ZMod (L * N')) -
      ((k.val * M : ℕ) : ZMod (L * N'))).valMinAbs.natAbs + 2 ≤ 2 * M + L := by
  have hL := NeZero.pos L
  have hM : 0 < M := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, zero_mul] at hMK
    exact mul_ne_zero (NeZero.ne L) (NeZero.ne N') hMK.symm
  obtain ⟨e, he, hq⟩ : ∃ e : ℤ, (-1 ≤ e ∧ e ≤ 1) ∧
      ((((a' / ℓ₁ / M : ℕ) : ℤ) : ZMod K) = (((k.val : ℤ) + e : ℤ) : ZMod K)) := by
    simp only [mem_insert, mem_singleton] at hk
    rcases hk with h | h | h
    · exact ⟨-1, by norm_num, by
        rw [Int.cast_natCast, h]; push_cast; rw [ZMod.natCast_zmod_val]; ring⟩
    · exact ⟨0, by norm_num, by
        rw [Int.cast_natCast, h]; push_cast; rw [ZMod.natCast_zmod_val]; ring⟩
    · exact ⟨1, by norm_num, by
        rw [Int.cast_natCast, h]; push_cast; rw [ZMod.natCast_zmod_val]⟩
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hq
  have hd : ((a' / ℓ₁ : ℕ) : ℤ) = M * ((a' / ℓ₁ / M : ℕ) : ℤ) + ((a' / ℓ₁ % M : ℕ) : ℤ) := by
    exact_mod_cast (Nat.div_add_mod (a' / ℓ₁) M).symm
  have hr : a' / ℓ₁ % M < M := Nat.mod_lt _ hM
  have h1 := Nat.div_add_mod (a / ℓ₁) L
  have h2 := Nat.div_add_mod (a' / ℓ₁) L
  have h3 : a / ℓ₁ % L < L := Nat.mod_lt _ hL
  have h4 : a' / ℓ₁ % L < L := Nat.mod_lt _ hL
  rw [hb] at h1
  have hMK' : ((L * N' : ℕ) : ℤ) = M * K := by exact_mod_cast hMK.symm
  generalize a' / ℓ₁ / M = c at hm hd
  generalize a' / ℓ₁ % M = r at hd hr
  generalize L * (a' / ℓ₁ / L) = P at h1 h2
  generalize a / ℓ₁ % L = s₁ at h1 h3
  generalize a' / ℓ₁ % L = s₂ at h2 h4
  generalize a' / ℓ₁ = b' at hd h2
  generalize a / ℓ₁ = b at h1 ⊢
  have hrep : (((b : ℤ) - b' + M * e + r : ℤ) : ZMod (L * N')) =
      ((b : ℕ) : ZMod (L * N')) - ((k.val * M : ℕ) : ZMod (L * N')) := by
    rw [← Int.cast_natCast (R := ZMod (L * N')) b,
      ← Int.cast_natCast (R := ZMod (L * N')) (k.val * M), ← Int.cast_sub,
      ZMod.intCast_eq_intCast_iff_dvd_sub, hMK']
    refine ⟨-m, ?_⟩
    push_cast
    linear_combination hd - (M : ℤ) * hm
  refine (Nat.add_le_add_right (ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hrep) 2).trans ?_
  obtain rfl | rfl | rfl : e = -1 ∨ e = 0 ∨ e = 1 := by omega
  all_goals omega

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The reduction of FBM1's domain `G̃_k` to the local gauges** (FBM1.tex l.256, QED3.tex
31a47c5 l.7215–7218): on the fine torus `(ℤ/ℓ₁ L N')^ι` with the cubes of side `sc = ℓ₁ M`
(corners on the multiples of `sc`, `sc K = ℓ₁ L N'`), a connection `A` of the total-connection
domain with cube side `M` blocks and enlargement `R ≥ 2 M + L` has a real part `A₀` with
`|A - A₀| ≤ t / ℓ₁`
and, for every cube `k`, a real potential `ν_k` with `|A₀ - dν_k| ≤ t / ℓ₁` on every link based
at a site of an `L`-block (of side `L ℓ₁`) meeting the three cubes around `k`: the hypotheses
`hA₀`, `hA` of `exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_coarseTransportMap` at
`θ₀ = θ₁ = t / ℓ₁`. The potential of cube `k` is that of the enlarged cube of its corner block
`M k`. -/
theorem IsLocallyGaugeBounded.exists_abs_sub_gradient_le {ℓ₁ L N' sc K : ℕ} [NeZero ℓ₁]
    [NeZero L] [NeZero N'] [NeZero K] (hNK : sc * K = ℓ₁ * (L * N')) (hdvd : ℓ₁ ∣ sc)
    {R t : ℝ} (hR : ((2 * (sc / ℓ₁) + L : ℕ) : ℝ) ≤ R)
    {A : CubicalCell (ι → ZMod (ℓ₁ * (L * N'))) ι 1 → ℂ}
    (hA : IsLocallyGaugeBounded ℓ₁ (L * N') (sc / ℓ₁) R t
      fun l ↦ A (LatticeLink.equivCubicalCell l)) :
    ∃ (A₀ : CubicalCell (ι → ZMod (ℓ₁ * (L * N'))) ι 1 → ℝ)
      (ν : (ι → ZMod K) → (ι → ZMod (ℓ₁ * (L * N'))) → ℝ),
      (∀ k x μ, (∃ x', torusCoarse L N' (torusCoarse ℓ₁ (L * N') x') =
          torusCoarse L N' (torusCoarse ℓ₁ (L * N') x) ∧
          x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + Pi.single μ 1) - ν k x)| ≤ t / ℓ₁) ∧
      ∀ l, ‖A l - A₀ l‖ ≤ t / ℓ₁ := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := hA
  have hℓ : (0 : ℝ) < ℓ₁ := by exact_mod_cast NeZero.pos ℓ₁
  have hsc : sc = ℓ₁ * (sc / ℓ₁) := (Nat.mul_div_cancel' hdvd).symm
  have hMK : sc / ℓ₁ * K = L * N' := by
    refine Nat.eq_of_mul_eq_mul_left (NeZero.pos ℓ₁) ?_
    rw [← mul_assoc, ← hsc, hNK]
  have hM0 : 0 < sc / ℓ₁ := Nat.pos_of_ne_zero fun h ↦ by
    rw [h, zero_mul] at hMK
    exact mul_ne_zero (NeZero.ne L) (NeZero.ne N') hMK.symm
  have hB₀ : ∀ l, B₀ l = ((B₀ l).re : ℂ) := fun l ↦ Complex.ext (by simp) (by simp [hre l])
  have hball : ∀ (z : ι → ZMod (L * N')) (y : ι → ZMod (ℓ₁ * (L * N'))),
      (∀ σ, (torusCoarse ℓ₁ (L * N') y σ - z σ).valMinAbs.natAbs ≤ 2 * (sc / ℓ₁) + L) →
      y ∈ enlargedCube ℓ₁ (L * N') (sc / ℓ₁) z R := fun z y hy ↦
    torusBlockBall_subset_enlargedCube hM0 z <|
      (pi_norm_le_iff_of_nonneg ((Nat.cast_nonneg _).trans hR)).2 fun σ ↦ by
        have h1 : (((torusCoarse ℓ₁ (L * N') y σ - z σ).valMinAbs.natAbs : ℕ) : ℝ) ≤
            ((2 * (sc / ℓ₁) + L : ℕ) : ℝ) := Nat.cast_le.2 (hy σ)
        simp only [Nat.cast_natAbs, Int.cast_abs] at h1
        rw [Int.norm_eq_abs]
        exact h1.trans hR
  choose ν hν using fun k : ι → ZMod K ↦
    h₀ fun σ ↦ (((k σ).val * (sc / ℓ₁) : ℕ) : ZMod (L * N'))
  refine ⟨fun c ↦ (B₀ (LatticeLink.equivCubicalCell.symm c)).re, ν, ?_, fun l ↦ ?_⟩
  · rintro k x μ ⟨x', hc, hx'⟩
    set z : ι → ZMod (L * N') := fun σ ↦ (((k σ).val * (sc / ℓ₁) : ℕ) : ZMod (L * N')) with hz
    have hx : ∀ σ, (torusCoarse ℓ₁ (L * N') x σ - z σ).valMinAbs.natAbs + 2 ≤
        2 * (sc / ℓ₁) + L := fun σ ↦ by
      have hσ := congrFun hc σ
      have hlt : ∀ y : ι → ZMod (ℓ₁ * (L * N')), (y σ).val / ℓ₁ < L * N' := fun y ↦
        Nat.div_lt_of_lt_mul (ZMod.val_lt (y σ))
      simp only [torusCoarse] at hσ
      rw [ZMod.val_cast_of_lt (hlt x), ZMod.val_cast_of_lt (hlt x'),
        ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (hlt x)),
        Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (hlt x'))] at hσ
      have hk := mem_cubeSites_cubeNeighbours_iff.1 hx' σ
      rw [hsc, ← Nat.div_div_eq_div_mul] at hk
      exact natAbs_valMinAbs_div_sub_mul_add_two_le hMK hσ.symm hk
    have hxm := hball z x fun σ ↦ by have := hx σ; omega
    have hxμ := hball z (x + Pi.single μ 1) fun σ ↦ by
      rcases torusCoarse_add_single x μ with h | h
      · rw [h]; have := hx σ; omega
      · rw [h, Pi.add_apply, add_sub_right_comm]
        have hs : ((Pi.single μ (1 : ZMod (L * N')) : ι → ZMod (L * N')) σ).valMinAbs.natAbs ≤
            1 := by
          by_cases hσ : σ = μ
          · subst hσ
            rw [Pi.single_eq_same]
            exact ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq (k := 1) (by simp)
          · rw [Pi.single_eq_of_ne hσ]
            simp
        have := (ZMod.natAbs_valMinAbs_add_le (torusCoarse ℓ₁ (L * N') x σ - z σ)
          ((Pi.single μ (1 : ZMod (L * N')) : ι → ZMod (L * N')) σ)).trans
            (Int.natAbs_add_le _ _)
        have := hx σ
        omega
    have h := hν k x hxm μ hxμ
    rw [gradient_apply, hB₀ ⟨x, μ⟩, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h
    simp only [LatticeLink.target] at h
    dsimp only
    rw [LatticeLink.equivCubicalCell_symm_linkEquiv, le_div_iff₀ hℓ, mul_comm]
    exact h
  · have e := congrFun hB (LatticeLink.equivCubicalCell.symm l)
    simp only [Equiv.apply_symm_apply, Pi.add_apply] at e
    rw [e, ← hB₀, add_sub_cancel_left, le_div_iff₀ hℓ, mul_comm]
    exact hB₁ _

/-- **`G̃_k` is closed under `A ↦ -A`** (QED3.tex 31a47c5 l.7215–7218: the real part, the gauge
representatives and the potentials change sign together). -/
theorem IsLocallyGaugeBounded.neg {n N M : ℕ} {R t : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (h : IsLocallyGaugeBounded n N M R t B) :
    IsLocallyGaugeBounded n N M R t (-B) := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  refine ⟨-B₀, -B₁, by rw [hB, neg_add], fun l ↦ by simp [hre l], fun l ↦ by simpa using hB₁ l,
    fun z₀ ↦ ?_⟩
  obtain ⟨ν, hν⟩ := h₀ z₀
  refine ⟨-ν, fun y hy μ hyμ ↦ ?_⟩
  have := hν y hy μ hyμ
  rwa [map_neg, Pi.neg_apply, Pi.neg_apply, Complex.ofReal_neg, neg_sub_neg, norm_sub_rev]

/-- **`G̃_k` is closed under `A ↦ Ā`** (QED3.tex 31a47c5 l.7215–7218: the real part and the
potentials are real and `‖Ā₁‖_∞ = ‖A₁‖_∞`). -/
theorem IsLocallyGaugeBounded.star {n N M : ℕ} {R t : ℝ}
    {B : LatticeLink (ι → ZMod (n * N)) ι → ℂ} (h : IsLocallyGaugeBounded n N M R t B) :
    IsLocallyGaugeBounded n N M R t (star B) := by
  obtain ⟨B₀, B₁, hB, hre, hB₁, h₀⟩ := h
  refine ⟨B₀, Star.star B₁, funext fun l ↦ ?_, hre, fun l ↦ by simpa using hB₁ l, h₀⟩
  simp [hB, Complex.conj_eq_iff_im.2 (hre l)]

end LatticeGauge.Abelian

namespace AffineSignedPerm

section Entries

open scoped Kronecker

variable {V B ι s : Type*} [Fintype V] [DecidableEq B] [Fintype B] [DecidableEq s] [Fintype s]

/-- **The entries of `𝒬♯ T 𝒬` at complex phases are bounded by those of `T`**: the row `i` of
`𝒬♯` carries `ψ(i)⁻¹`, the column `j` of `𝒬` carries `ψ(j) / |E_j|`, so
`|(𝒬♯ T 𝒬)(i, j)| ≤ c₁ c₀ |T((β i, ·), (β j, ·))| / |E_j|` when `|ψ| ≤ c₀` and `|ψ⁻¹| ≤ c₁`
(`E_j` the block of `j`). -/
theorem norm_blockLiftUnits_mul_mul_blockAverageUnits_apply_le (β : V → B) {ψ : V → ℂˣ}
    {c₀ c₁ : ℝ} (hψ₀ : ∀ v, ‖(ψ v : ℂ)‖ ≤ c₀) (hψ₁ : ∀ v, ‖(((ψ v)⁻¹ : ℂˣ) : ℂ)‖ ≤ c₁)
    (T : Matrix (B × s) (B × s) ℂ) (i j : V × s) :
    ‖(blockLiftUnits β ψ * T * blockAverageUnits β ψ : Matrix (V × s) (V × s) ℂ) i j‖ ≤
      c₁ * c₀ * ‖T (β i.1, i.2) (β j.1, j.2)‖ / (#{v | β v = β j.1} : ℕ) := by
  have h : (blockLiftUnits β ψ * T * blockAverageUnits β ψ : Matrix (V × s) (V × s) ℂ) i j =
      (((ψ i.1)⁻¹ : ℂˣ) : ℂ) * T (β i.1, i.2) (β j.1, j.2) *
        ((ψ j.1 : ℂ) * ((#{v | β v = β j.1} : ℕ) : ℂ)⁻¹) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (β j.1, j.2) (fun b _ hb ↦ by
        rw [blockAverageUnits_apply, ite_eq_right fun h ↦ hb (Prod.ext h.1.symm h.2.symm),
          mul_zero])
        (by simp),
      blockAverageUnits_apply, ite_eq_left ⟨rfl, rfl⟩, Matrix.mul_apply,
      Finset.sum_eq_single (β i.1, i.2) (fun a _ ha ↦ by
        rw [blockLiftUnits_apply, ite_eq_right fun h ↦ ha (Prod.ext h.1.symm h.2.symm),
          zero_mul])
        (by simp), blockLiftUnits_apply, ite_eq_left ⟨rfl, rfl⟩]
  have hc₁ : 0 ≤ c₁ := (norm_nonneg _).trans (hψ₁ i.1)
  rw [h, norm_mul, norm_mul, norm_mul, norm_inv, Complex.norm_natCast]
  calc ‖(((ψ i.1)⁻¹ : ℂˣ) : ℂ)‖ * ‖T (β i.1, i.2) (β j.1, j.2)‖ *
        (‖(ψ j.1 : ℂ)‖ * ((#{v | β v = β j.1} : ℕ) : ℝ)⁻¹)
      ≤ c₁ * ‖T (β i.1, i.2) (β j.1, j.2)‖ * (c₀ * ((#{v | β v = β j.1} : ℕ) : ℝ)⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hψ₁ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hψ₀ _) (by positivity)) (by positivity)
          (mul_nonneg hc₁ (norm_nonneg _))
    _ = c₁ * c₀ * ‖T (β i.1, i.2) (β j.1, j.2)‖ / (#{v | β v = β j.1} : ℕ) := by ring

omit [Fintype B] [Fintype s] in
/-- **The entries of the block mean with trivial phases** have norm at most `1`. -/
theorem norm_blockMeanUnits_one_apply_le (β : V → B) (i j : V × s) :
    ‖blockMeanUnits (s := s) β 1 i j‖ ≤ 1 := by
  rw [blockMeanUnits_one_apply]
  split_ifs
  · rw [norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast Finset.card_pos.2 ⟨i.1, by simp⟩)
  · simp

/-- **The entries of the penalty pieces with `Π₁ = 1`**: for a Hermitian involution `Γ` and a
coarse projection `P` with entries of norm at most `1`, the entries of `E_σ (1 - P)` and `E_σ P`
(`E_σ = (1 + σ (1 ⊗ Γ)) / 2`, `penaltyPiece`) have norm at most `1 + |s|` (the entries of `Γ`
are at most `1`, `entry_norm_bound_of_unitary`). -/
theorem norm_penaltyPiece_one_apply_le [Fintype ι] [DecidableEq ι] {Γ : Matrix s s ℂ}
    (hΓ : Γ.IsHermitian) (hΓΓ : Γ * Γ = 1) {P : Matrix (ι × s) (ι × s) ℂ}
    (hP : ∀ i j, ‖P i j‖ ≤ 1) (a : Bool × Bool) (i j : ι × s) :
    ‖penaltyPiece ((1 : Matrix ι ι ℂ) ⊗ₖ Γ) 1 P a i j‖ ≤ 1 + Fintype.card s := by
  obtain ⟨i₁, i₂⟩ := i
  have hU : Γ ∈ Matrix.unitaryGroup s ℂ :=
    Matrix.mem_unitaryGroup_iff.2 (by rw [Matrix.star_eq_conjTranspose, hΓ.eq, hΓΓ])
  have hX : ∀ k, ‖(if a.2 then P else 1 - P) k j‖ ≤ 2 := fun k ↦ by
    have h1 : ‖(1 : Matrix (ι × s) (ι × s) ℂ) k j‖ ≤ 1 := by
      rw [Matrix.one_apply]
      split_ifs <;> simp
    split_ifs
    · linarith [hP k j]
    · rw [Matrix.sub_apply]
      linarith [norm_sub_le ((1 : Matrix (ι × s) (ι × s) ℂ) k j) (P k j), hP k j]
  have h1 : ∑ k, ‖(1 : Matrix (ι × s) (ι × s) ℂ) (i₁, i₂) k‖ = 1 := by
    rw [Finset.sum_eq_single (i₁, i₂) (fun k _ hk ↦ by rw [Matrix.one_apply_ne' hk, norm_zero])
      (by simp), Matrix.one_apply_eq, norm_one]
  have hS : ∑ k, ‖((1 : Matrix ι ι ℂ) ⊗ₖ Γ) (i₁, i₂) k‖ ≤ Fintype.card s := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i₁ (fun k₁ _ hk ↦ sum_eq_zero fun k₂ _ ↦ by
        rw [kronecker_apply, Matrix.one_apply_ne' hk, zero_mul, norm_zero]) (by simp)]
    calc ∑ k₂, ‖((1 : Matrix ι ι ℂ) ⊗ₖ Γ) (i₁, i₂) (i₁, k₂)‖ ≤ ∑ _k₂ : s, (1 : ℝ) :=
          sum_le_sum fun k₂ _ ↦ by
            rw [kronecker_apply, Matrix.one_apply_eq, one_mul]
            exact entry_norm_bound_of_unitary hU _ _
      _ = Fintype.card s := by simp
  have hσ : ‖(if a.1 then (1 : ℂ) else -1)‖ = 1 := by split_ifs <;> simp
  have hE : ∑ k, ‖((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) •
      ((1 : Matrix ι ι ℂ) ⊗ₖ Γ))) (i₁, i₂) k‖ ≤ (1 + Fintype.card s) / 2 := by
    calc ∑ k, ‖((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) •
          ((1 : Matrix ι ι ℂ) ⊗ₖ Γ))) (i₁, i₂) k‖
        ≤ ∑ k, 1 / 2 * (‖(1 : Matrix (ι × s) (ι × s) ℂ) (i₁, i₂) k‖ +
          ‖((1 : Matrix ι ι ℂ) ⊗ₖ Γ) (i₁, i₂) k‖) := sum_le_sum fun k _ ↦ by
          rw [Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
            norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
          refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans ?_) (by norm_num)
          rw [norm_mul, hσ, one_mul]
      _ = 1 / 2 * (∑ k, ‖(1 : Matrix (ι × s) (ι × s) ℂ) (i₁, i₂) k‖ +
          ∑ k, ‖((1 : Matrix ι ι ℂ) ⊗ₖ Γ) (i₁, i₂) k‖) := by rw [← mul_sum, sum_add_distrib]
      _ ≤ 1 / 2 * (1 + Fintype.card s) := by rw [h1]; gcongr
      _ = (1 + Fintype.card s) / 2 := by ring
  rw [penaltyPiece, Matrix.mul_apply]
  calc ‖∑ k, ((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) •
        ((1 : Matrix ι ι ℂ) ⊗ₖ Γ))) (i₁, i₂) k * (if a.2 then P else 1 - P) k j‖
      ≤ ∑ k, ‖((1 / 2 : ℂ) • (1 + (if a.1 then (1 : ℂ) else -1) •
        ((1 : Matrix ι ι ℂ) ⊗ₖ Γ))) (i₁, i₂) k‖ * 2 :=
        (norm_sum_le _ _).trans (sum_le_sum fun k _ ↦ (norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_left (hX k) (norm_nonneg _)))
    _ ≤ (1 + Fintype.card s) / 2 * 2 := by rw [← sum_mul]; gcongr
    _ = 1 + Fintype.card s := by ring

end Entries

section Gauge

open ZMod LatticeGauge LatticeGauge.Abelian Complex
open scoped Kronecker

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **Reduction of FBM1 Proposition 6.1 (analyticity and the activity bound) to the local
gauges** (FBM1.tex §6; QED3.tex 31a47c5 `prop:local-determinant-expansion` l.8280): in the
setting of `exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_of_gauge` with the coarse mean
`P = Π_π(1)` (`𝒬♯ Π_π(1) 𝒬 = Π_L`), let `A₀` be a real connection that is, on the links based
in the `L`-blocks meeting the enlarged cube of each corner `k`, within `θ₀` of `dν_k`. Under the
smallness conditions of that theorem, every local determinant term `Ẽ(Z, ·)` is analytic on the
open set `{A | ∀ l, |A l - A₀ l| < θ₁}` and bounded there by
`2π ℓ₁⁻¹ b² e (1 + |s|) (#rows(Z) / (ℓ₁^{n+1} |G|)) 2^(n+4) r^{K_c} C ℓ₁ r^{-#Z} / b` (`|G|` signed
permutations). These are the conclusions of
`exists_analyticOnNhd_localDeterminantC` at the reference data of `gaugeReference_spec`, the
compressed penalty pieces bounded by `q₀ = e (1 + |s|) / (ℓ₁^{n+1} |G|)`
(`IsTorusBlocks.card_filter`, `norm_blockLiftUnits_mul_mul_blockAverageUnits_apply_le`,
`norm_penaltyPiece_one_apply_le`,
`|ψ|, |ψ⁻¹| ≤ e^{|q| Λ θ₁}` and `2 |q| Λ θ₁ ≤ 1`). The model domain `G̃_k` is a union of such
sets (`IsLocallyGaugeBounded.exists_abs_sub_gradient_le`). The constants are uniform in
`b ∈ [b₀, b₁]` (quantified after them; smallness conditions at `b₁`). -/
theorem exists_analyticOnNhd_localDeterminantC_of_gauge (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ {B B₁ Bc : Type*} [DecidableEq B] [DecidableEq B₁] [Fintype B₁] [DecidableEq Bc]
      (N : ℕ) [NeZero N] (p : (Fin (n + 1) → ℤ) →+ (Fin (n + 1) → ZMod N)),
      (∀ μ, p (Pi.single μ 1) = Pi.single μ 1) →
      ∀ (ℓ₁ : ℕ) [NeZero ℓ₁] (β : (Fin (n + 1) → ZMod N) → B), IsTorusBlocks (L * ℓ₁) β →
      ∀ (β₁ : (Fin (n + 1) → ZMod N) → B₁), IsTorusBlocks ℓ₁ β₁ →
      blockMean (s := s)
          (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦ β v.1) 1 *
          blockMean (fun v ↦ β₁ v.1) 1 = blockMean (fun v ↦ β v.1) 1 →
      ∀ (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / ℓ₁ →
      ∀ (sc K : ℕ) [NeZero K], sc * K = N → L * ℓ₁ ∣ sc → Odd (sc / (L * ℓ₁)) →
      3 * sc + L * ℓ₁ ≤ N → 4 * (L * ℓ₁) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ π : B₁ → Bc, (∀ ψ : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) → ℂˣ,
        blockLiftUnits (s := s) (fun v : (Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1)) ↦
          β₁ v.1) ψ * blockMeanUnits π 1 * blockAverageUnits (fun v : (Fin (n + 1) → ZMod N) ×
            SignedPerm (Fin (n + 1)) ↦ β₁ v.1) ψ = blockMeanUnits (fun v ↦ β v.1) ψ) →
      ∀ (q : ℝ) (k : ℕ) (lift : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ℤ),
      (∀ x, p (lift x) = x) →
      (∀ x x', β x = β x' → blockIndex (L ^ k) (lift x) = blockIndex (L ^ k) (lift x')) →
      (∀ z x, blockIndex (L ^ k) z = blockIndex (L ^ k) (lift x) → β (p z) = β x) →
      ∀ (A₀ : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ)
        (ν : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod N) → ℝ) (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', β x' = β x ∧ x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + p (Pi.single μ 1)) - ν k x)| ≤ θ₀) →
      CV * (|q| * ((ℓ₁ + (n + 1) * L ^ k) * θ₀)) * C ≤ 1 / 2 →
      2 * |q| * ((n + 1) * L ^ k * θ₁) ≤ 1 →
      (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 *
          (|ρ| + 1)))) + 4 * ((ℓ₁ : ℝ)⁻¹ * b₁) * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((n + 1) * L)) * (4 * |q| * ((n + 1) * L ^ k * θ₁)))))) *
        (2 * (C * ℓ₁)) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (Real.exp (ϑ / ℓ₁) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)))) +
          4 * ((ℓ₁ : ℝ)⁻¹ * b₁) * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((n + 1) * L)) * (4 * |q| * ((n + 1) * L ^ k * θ₁))))))) *
              (C * ℓ₁) ≤
        1 / 2 →
      ∀ Z : Finset κ',
      (∀ A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ,
        (∀ l, ‖A l - A₀ l‖ < θ₁) →
        ‖localDeterminantC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift
          ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMean π 1) X' Z A‖ ≤
        2 * Real.pi * ((ℓ₁ : ℝ)⁻¹ * b ^ 2) * (Real.exp 1 * (1 + Fintype.card s) /
          ((ℓ₁ : ℝ) ^ (n + 1) * Fintype.card (SignedPerm (Fin (n + 1))))) *
          (#(blockedRowSupport (s := s) (N := N) sc X' Z) *
            (2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z)) / b) ∧
      AnalyticOnNhd ℂ (localDeterminantC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift
        ((1 : Matrix B₁ B₁ ℂ) ⊗ₖ Γ) (blockMean π 1) X' Z)
        {A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ | ∀ l, ‖A l - A₀ l‖ < θ₁} ∧
      ∀ A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ,
        (∀ l, ‖A l - A₀ l‖ < θ₁) → ∀ y : ℝ, (weightedRowNorm (expWeight (ϑ / ℓ₁)
          (fun x x' : ((Fin (n + 1) → ZMod N) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedPropagatorAtC γ w ρ p β₁ L ℓ₁ (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k lift
            (blockMean π 1) X' Z A y) : ℝ) ≤ 2 ^ (n + 4) * r ^ Kc * (C * ℓ₁) / r ^ #Z := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_analyticOnNhd_localDeterminantC γ w ρ hn hγ hγγ hw hρ hw0 L hb₀ hb₀₁ hbL (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun b hb₀b hbb₁ {B B₁ Bc} _ _ _ _ N _ p hp ℓ₁ _ β hβt β₁
    hβ₁t
    hL₁ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc κ' _ _ X' Kc hX' r hr π hQPQ q k lift
    hlift hβctr hβk A₀ ν θ₀ θ₁ hθ₀ hA₀ h1 h2 h3 h4 Z ↦ ?_⟩
  classical
  rcases lt_or_ge θ₁ 0 with hneg | hθ₁
  · have hE : {A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ |
        ∀ l, ‖A l - A₀ l‖ < θ₁} = ∅ :=
      Set.eq_empty_of_forall_notMem fun A hA ↦
        (norm_nonneg _).not_gt ((hA (linkEquiv (0, 0))).trans hneg)
    exact ⟨fun A hA ↦ absurd ((hA (linkEquiv (0, 0))).trans hneg) (norm_nonneg _).not_gt,
      by rw [hE]; exact analyticOnNhd_empty,
      fun A hA ↦ absurd ((hA (linkEquiv (0, 0))).trans hneg) (norm_nonneg _).not_gt⟩
  set τ := nestedPhaseMap p L k lift with hτdef
  set ctr : (Fin (n + 1) → ZMod N) → Fin (n + 1) → ZMod N :=
    fun x ↦ p (blockCenter (L ^ k) (blockIndex (L ^ k) (lift x))) with hctrdef
  set Λ : ℝ := (n + 1) * L ^ k with hΛdef
  have hΛ : 1 ≤ Λ := one_le_mul_of_one_le_of_one_le (by linarith [n.cast_nonneg (α := ℝ)])
    (one_le_pow₀ (by exact_mod_cast hL.pos))
  have hctr : ∀ x x', β x = β x' → ctr x = ctr x' := fun x x' h ↦
    congrArg (fun z ↦ p (blockCenter (L ^ k) z)) (hβctr x x' h)
  have hτd : ∀ (f : (Fin (n + 1) → ZMod N) → ℝ) v, τ (fun l ↦ ((f ((linkEquiv.symm l).1 +
      p (Pi.single (linkEquiv.symm l).2 1)) - f (linkEquiv.symm l).1 : ℝ) : ℂ)) v =
        ((f v.1 - f (ctr v.1) : ℝ) : ℂ) := nestedPhaseMap_gradient p L k hlift
  have hτr : ∀ (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℝ) v,
      (τ (fun l ↦ (A l : ℂ)) v).im = 0 := fun A v ↦ by
    rw [hτdef, nestedPhaseMap_ofReal]
    exact Complex.ofReal_im _
  have hτb : ∀ (A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ) v (ε : ℝ),
      (∀ y μ, β y = β v.1 → ‖A (linkEquiv (y, μ))‖ ≤ ε) → ‖τ A v‖ ≤ Λ * ε := fun A v ε hA ↦
    norm_nestedPhaseMap_le_of_blockIndex p hL k lift A v fun z μ hz ↦ hA _ μ (hβk z v.1 hz)
  have hβ := fun x ↦ hβt.exists_photonCube (Nat.pos_of_ne_zero (NeZero.ne (L * ℓ₁))) hp x
  have hnest : ∀ x x', β₁ x = β₁ x' → β x = β x' := fun _ _ h ↦ hβt.nest hβ₁t h
  obtain ⟨hu, hφ₁, hφL⟩ := gaugeReference_spec p hnest sc q τ ctr hctr hτd hτb A₀ ν hA₀
  obtain ⟨hδ0, hδu, hδφ, hδ1⟩ := gaugeReference_distances_le (q := q)
    (Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne ℓ₁))) (by linarith : (0 : ℝ) ≤ Λ) hθ₀ CV C
  replace hu := fun k x μ hx ↦ (hu k x μ hx).trans hδu
  replace hφ₁ := fun k ↦ (hφ₁ k).imp fun _ h v hv ↦ (h v hv).trans hδφ
  replace hφL := fun k ↦ (hφL k).imp fun _ h v hv ↦ (h v hv).trans hδφ
  replace h1 := hδ1.trans_le h1
  have hqθ : |q| * θ₁ ≤ 1 / 2 := by
    have : |q| * θ₁ ≤ |q| * (Λ * θ₁) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hθ₁ hΛ) (abs_nonneg q)
    linarith
  have hψ : ∀ {A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ},
      (∀ l, ‖A l - A₀ l‖ ≤ θ₁) → ∀ v, ‖(expPhaseC q τ A v : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) ∧
        ‖(((expPhaseC q τ A v)⁻¹ : ℂˣ) : ℂ)‖ ≤ Real.exp (|q| * (Λ * θ₁)) := fun hA ↦
    norm_expPhaseC_le_and_norm_inv_le q τ (fun v ↦ hτr A₀ v) fun v ↦ by
      rw [← Pi.sub_apply, ← map_sub]
      exact hτb _ v θ₁ fun y μ _ ↦ hA _
  have hcc : Real.exp (|q| * (Λ * θ₁)) * Real.exp (|q| * (Λ * θ₁)) ≤ Real.exp 1 := by
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith
  have hP : ∀ i j, ‖blockMean (s := s) π 1 i j‖ ≤ 1 := fun i j ↦ by
    rw [blockMean_one]
    exact norm_blockMeanUnits_one_apply_le π i j
  have h𝒟 : IsOpen {A : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ |
      ∀ l, ‖A l - A₀ l‖ < θ₁} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun l ↦
      isOpen_lt ((continuous_apply l).sub continuous_const).norm continuous_const
  have H := hspec b hb₀b hbb₁ N p hp ℓ₁ β hβt β₁ hβ₁t 1 hL₁ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd
    hN3 hsc
    κ' X' Kc hX' r hr (fun l ↦ Circle.exp (q * A₀ l))
    (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
    (fun v ↦ Circle.exp (q * (τ (fun l ↦ (A₀ l : ℂ)) v).re))
    (fun k x ↦ Circle.exp (q * ν k x)) (|q| * ((ℓ₁ + Λ) * θ₀) / ℓ₁)
    hδ0 hu hφ₁ hφL h1 (blockMean π 1) (blockMean_mul_self _ _)
    (kronecker_one_mul_blockMean _ _ Γ) q k lift _ h𝒟 (Real.exp 1 * (1 + Fintype.card s) /
      ((ℓ₁ : ℝ) ^ (n + 1) * Fintype.card (SignedPerm (Fin (n + 1)))))
    (by positivity)
    (fun A hA x i j ↦ (norm_blockLiftUnits_mul_mul_blockAverageUnits_apply_le _
      (fun v ↦ (hψ (fun l ↦ (hA l).le) v).1) (fun v ↦ (hψ (fun l ↦ (hA l).le) v).2) _ i j).trans
        (by
          rw [card_filter_fst_eq_mul (C := SignedPerm (Fin (n + 1))) fun x ↦ β₁ x = β₁ j.1.1,
            hβ₁t.card_filter (Nat.pos_of_ne_zero (NeZero.ne ℓ₁)) hp, Nat.cast_mul, Nat.cast_pow]
          exact div_le_div_of_nonneg_right (mul_le_mul hcc
            (norm_penaltyPiece_one_apply_le hΓ hΓΓ hP x _ _) (norm_nonneg _) (Real.exp_pos 1).le)
            (by positivity)))
    (2 * |q| * θ₁) (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1))) _ _
    (by positivity) (by positivity)
    (fun A hA l ↦ norm_expLinkC_sub_circleExp_le q (hA l).le hqθ)
    (fun r σ ↦ sum_norm_bondHopping_apply_le hγ hγγ w ρ r _ σ) le_rfl
    (fun A hA a ↦ by
      rw [blockMean_one]
      exact coe_weightedRowNorm_penaltyPiece_expPhaseC_sub_le hp hβ hnest hΓ hΓΓ π hQPQ q τ hΛ
        hτr hτb (fun l ↦ (hA l).le) h2 hϑ.le a)
    (fun A hA a x e hne ↦ by
      rw [blockMean_one] at hne
      exact torusSupDist_le_of_penaltyPiece_blockMeanUnits_one_ne_zero hp hβ hnest Γ π hQPQ _ a
        x e hne)
    h3 h4 Z
  exact ⟨H.1, H.2.1, H.2.2.2⟩

/-- **Reduction of FBM1 Proposition 6.1 (analyticity and the activity bound) at FBM1's objects
to the local gauges** (FBM1.tex §6, (local-determinant-definition) l.1488–1500; QED3.tex 31a47c5
`prop:local-determinant-expansion` l.8280): on the torus `(ℤ/L^{k₀} L N')^{n+1}` with FBM1's
objects (as in `exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_coarseTransportMap`), for a
real connection `A₀` within `θ₀` of local pure gauges and the smallness conditions of that
theorem, FBM1's local determinant term `Ẽ_{k₀}(Z, ·)` (with the transported coarse mean
`P_L(A)`) is analytic on the open set `|A - A₀| < θ₁` and bounded there by
`2π ℓ₁⁻¹ b² e (1 + |s|) (#rows(Z) / (ℓ₁^{n+1} |G|)) 2^(n+4) r^{K_c} C ℓ₁ r^{-#Z} / b`,
`ℓ₁ = L^{k₀}`. Corollary of
`exists_analyticOnNhd_localDeterminantC_of_gauge` at depth `k₀ + 1` with the untransported mean
`Π = blockMean (torusCoarse L N') 1` (`localDeterminantC_succ_torusLift_eq`). The constants are
uniform in `b ∈ [b₀, b₁]` (quantified after them; smallness conditions at `b₁`). -/
theorem exists_analyticOnNhd_localDeterminantC_coarseTransportMap_of_gauge (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ (N' k₀ : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (q : ℝ) (A₀ : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℝ)
        (ν : (Fin (n + 1) → ZMod K) → (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) → ℝ)
        (θ₀ θ₁ : ℝ), 0 ≤ θ₀ →
      (∀ k x μ, (∃ x', torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x') =
          torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x) ∧
          x' ∈ cubeSites sc K (cubeNeighbours k)) →
        |A₀ (linkEquiv (x, μ)) - (ν k (x + Pi.single μ 1) - ν k x)| ≤ θ₀) →
      CV * (|q| * ((((L ^ k₀ : ℕ) : ℝ) + (n + 1) * L ^ (k₀ + 1)) * θ₀)) * C ≤ 1 / 2 →
      2 * |q| * ((n + 1) * L ^ (k₀ + 1) * θ₁) ≤ 1 →
      (Real.exp (ϑ / (L ^ k₀ : ℕ)) * (2 * |q| * θ₁ * (Fintype.card s *
          (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)))) + 4 * (((L ^ k₀ : ℕ) : ℝ)⁻¹ * b₁) *
          ((1 + Fintype.card s) / 2 * (2 * (Real.exp (ϑ * ((n + 1) * L)) *
            (4 * |q| * ((n + 1) * L ^ (k₀ + 1) * θ₁)))))) * (2 * (C * (L ^ k₀ : ℕ))) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / sc + (Real.exp (ϑ / (L ^ k₀ : ℕ)) * (2 * |q| * θ₁ *
          (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)))) +
          4 * (((L ^ k₀ : ℕ) : ℝ)⁻¹ * b₁) * ((1 + Fintype.card s) / 2 *
            (2 * (Real.exp (ϑ * ((n + 1) * L)) * (4 * |q| * ((n + 1) * L ^ (k₀ + 1) * θ₁))))))) *
              (C * (L ^ k₀ : ℕ)) ≤ 1 / 2 →
      ∀ Z : Finset κ',
      (∀ A : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ,
        (∀ l, ‖A l - A₀ l‖ < θ₁) →
        ‖localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N'))
          L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k₀ torusLift (1 ⊗ₖ Γ)
          (blockMeanUnits (torusCoarse L N') (expPhaseC q
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A)) X' Z A‖ ≤
        2 * Real.pi * (((L ^ k₀ : ℕ) : ℝ)⁻¹ * b ^ 2) * (Real.exp 1 * (1 + Fintype.card s) /
          (((L ^ k₀ : ℕ) : ℝ) ^ (n + 1) * Fintype.card (SignedPerm (Fin (n + 1))))) *
          (#(blockedRowSupport (s := s) (N := L ^ k₀ * (L * N')) sc X' Z) *
            (2 ^ (n + 4) * r ^ Kc * (C * (L ^ k₀ : ℕ)) / r ^ #Z)) / b) ∧
      AnalyticOnNhd ℂ (fun A ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k₀
          torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC q
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A)) X' Z A)
        {A : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ |
          ∀ l, ‖A l - A₀ l‖ < θ₁} ∧
      ∀ A : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ,
        (∀ l, ‖A l - A₀ l‖ < θ₁) → ∀ y : ℝ, (weightedRowNorm (expWeight (ϑ / (L ^ k₀ : ℕ))
          (fun x x' : ((Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedPropagatorAtC γ w ρ (torusCast (L ^ k₀ * (L * N')))
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k₀
            torusLift (blockMeanUnits (torusCoarse L N') (expPhaseC q
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A)) X' Z A y) :
            ℝ) ≤ 2 ^ (n + 4) * r ^ Kc * (C * (L ^ k₀ : ℕ)) / r ^ #Z := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_analyticOnNhd_localDeterminantC_of_gauge γ w ρ hn hγ hγγ hw hρ hw0 L hL hb₀ hb₀₁ hbL
      (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun b hb₀b hbb₁ N' k₀ _ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK
    hdvd hodd
    hN3 hsc κ' _ _ X' Kc hX' r hr q A₀ ν θ₀ θ₁ hθ₀ hA₀ h1 h2 h3 h4 Z ↦ ?_⟩
  have hN : ∀ e, #{v : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1)) |
      torusCoarse (L ^ k₀) (L * N') v.1 = e} =
        (L ^ k₀) ^ Fintype.card (Fin (n + 1)) * Fintype.card (SignedPerm (Fin (n + 1))) :=
    fun e ↦ by
      rw [← card_filter_torusCoarse_eq (ι := Fin (n + 1)) (L := L ^ k₀) (N' := L * N') e]
      exact card_filter_fst_eq_mul (C := SignedPerm (Fin (n + 1)))
        fun x : Fin (n + 1) → ZMod (L ^ k₀ * (L * N')) ↦ torusCoarse (L ^ k₀) (L * N') x = e
  have H := hspec b hb₀b hbb₁ (L ^ k₀ * (L * N')) (torusCast _) (fun μ ↦ torusCast_single _ μ) (L ^
    k₀)
    (fun x ↦ torusCoarse L N' (torusCoarse (L ^ k₀) (L * N') x))
    (isTorusBlocks_torusCoarse_torusCoarse _ _ _) (torusCoarse (L ^ k₀) (L * N'))
    (isTorusBlocks_torusCoarse _ _)
    (blockMean_one_comp_mul_blockMean_one (s := s)
      (fun v : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1)) ↦
        torusCoarse (L ^ k₀) (L * N') v.1) (torusCoarse L N'))
    Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr (torusCoarse L N')
    (fun ψ ↦ blockLiftUnits_mul_blockMeanUnits_one_mul_blockAverageUnits _ hN _ ψ)
    q (k₀ + 1) torusLift (torusCast_torusLift _)
    (fun x x' h ↦ by
      rw [blockIndex_pow_succ_torusLift, blockIndex_pow_succ_torusLift]
      exact congrArg torusLift h)
    (fun z x h ↦ by
      rw [torusCoarse_torusCoarse_torusCast, h, ← torusCoarse_torusCoarse_torusCast,
        torusCast_torusLift])
    A₀ ν θ₀ θ₁ hθ₀ (fun k x μ hx ↦ by rw [torusCast_single]; exact hA₀ k x μ hx) h1 h2 h3 h4 Z
  rw [show localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
      (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL q (k₀ + 1)
      torusLift (1 ⊗ₖ Γ) (blockMean (torusCoarse L N') 1) X' Z = _ from funext fun A ↦
    localDeterminantC_succ_torusLift_eq γ w ρ k₀ (torusCast _) (L ^ k₀) (m + ρ / 2 * ∑ i, w i)
      sc Γ b bL q X' Z A] at H
  rw [show blockedPropagatorAtC γ w ρ (torusCast (L ^ k₀ * (L * N')))
      (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL q (k₀ + 1)
      torusLift (blockMean (torusCoarse L N') 1) X' Z = _ from funext fun A ↦
    blockedPropagatorAtC_succ_torusLift_eq γ w ρ k₀ (torusCast _) (L ^ k₀) (m + ρ / 2 * ∑ i, w i)
      sc Γ b bL q X' Z A] at H
  exact H

end Gauge

section DeltaZ

open ZMod LatticeGauge LatticeGauge.Abelian Complex
open scoped Kronecker

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **Reduction of FBM1 Proposition 6.1 (the first identity of eq:local-determinant-quotient) on
FBM1's domain `G̃_k` to smallness conditions** (FBM1.tex l.2155–2157; QED3.tex 31a47c5
`eq:local-determinant-quotient`): on the torus `(ℤ/L^{k₀} L N')^{n+1}` with FBM1's objects (as in
`exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_coarseTransportMap`), every connection `A` of
the total-connection domain `IsLocallyGaugeBounded (L^{k₀}) (L N') M (5 M) t` (FBM1's `G̃_k` with
its `11 M` enlargements, `M = sc / L^{k₀}` blocks, closed bound `t`) has `F_∞(A)` invertible,
`δZ_{k₀}(A) = e^{c_k^d n_k + ∑_Z Ẽ_{k₀}(Z, A)}` and every integral `Ẽ_{k₀}(Z, A)` absolutely
convergent (QED3.tex 31a47c5 l.8281–8282), under the smallness conditions of the local-gauge
form at `θ₀ = θ₁ = t / L^{k₀}` (`IsLocallyGaugeBounded.exists_abs_sub_gradient_le`), written with
the scale cancelled. The first reads `C_V C |q| (1 + (n + 1) L) t ≤ 1/2`: the phases may deviate
`ℓ₁` times more than the links (`exists_weightedRowNorm_blockedChamberDirac_inv_le_of_small`).
The others involve `|q| t`, `b`, `e^{ϑ / L^{k₀}} ≤ e^ϑ` and `C_C / M` (`M = sc / L^{k₀}`) only,
so at FBM1's parameters (`q = e_k`, `t = e_k^{-1+ε}`, `|q| t = e_k^ε`) all hold uniformly in
`k₀`. The constants are uniform in
`b ∈ [b₀, b₁]` (quantified after them; smallness conditions at `b₁`). -/
theorem exists_coarseDetC_eq_exp_sum_localDeterminantC_of_isLocallyGaugeBounded (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ CV : ℝ, 0 ≤ CV ∧ ∃ CC : ℝ, 0 ≤ CC ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ (N' k₀ : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (Kc : ℕ), (∀ k, #(X' k) ≤ Kc) → ∀ r : ℝ, 1 ≤ r →
      ∀ (q t : ℝ)
        (A : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ),
      IsLocallyGaugeBounded (L ^ k₀) (L * N') (sc / L ^ k₀) ((5 * (sc / L ^ k₀) : ℕ) : ℝ) t
        (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
      CV * C * (|q| * ((1 + (n + 1) * L) * t)) ≤ 1 / 2 →
      2 * |q| * ((n + 1) * L * t) ≤ 1 →
      (Real.exp (ϑ / (L ^ k₀ : ℕ)) * (2 * |q| * t * (Fintype.card s *
          (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)))) + 4 * b₁ *
          ((1 + Fintype.card s) / 2 * (2 * (Real.exp (ϑ * ((n + 1) * L)) *
            (4 * |q| * ((n + 1) * L * t)))))) * (2 * C) ≤ 1 / 2 →
      (2 : ℝ) ^ (n + 3) * r ^ Kc * (CC / (sc / L ^ k₀ : ℕ) + (Real.exp (ϑ / (L ^ k₀ : ℕ)) *
          (2 * |q| * t * (Fintype.card s * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)))) +
          4 * b₁ * ((1 + Fintype.card s) / 2 * (2 * (Real.exp (ϑ * ((n + 1) * L)) *
              (4 * |q| * ((n + 1) * L * t))))))) * C ≤ 1 / 2 →
      IsUnit (blockedChamberDiracC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (m + ρ / 2 * ∑ i, w i)
          (expLinkC q A) (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k₀) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A) *
              blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
                torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC q (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A))
          (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k₀) (L * N') v.1)
            (expPhaseC q (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A) *
              blockMeanUnits (torusCoarse L N') (expPhaseC q
                (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A) *
              blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
                torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC q (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A))
          (fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * b : ℝ) : ℂ))).det ∧
      coarseDetC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (m + ρ / 2 * ∑ i, w i)
          (torusCoarse (L ^ k₀) (L * N')) Γ (blockMeanUnits (torusCoarse L N') (expPhaseC q
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
          b bL ((L ^ k₀ : ℕ) : ℝ)⁻¹ q L k₀ torusLift A =
        Complex.exp (((Fintype.card s * ((1 - ((L : ℝ) ^ (n + 1))⁻¹) * Real.log b +
          ((L : ℝ) ^ (n + 1))⁻¹ * Real.log (b + bL)) * ((L * N' : ℕ) : ℝ) ^ (n + 1) : ℝ) : ℂ) +
          ∑ Z : Finset κ', localDeterminantC γ w ρ
            (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
            (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k₀ torusLift (1 ⊗ₖ Γ)
            (blockMeanUnits (torusCoarse L N') (expPhaseC q
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A)) X' Z A) ∧
      ∀ Z : Finset κ', MeasureTheory.IntegrableOn (localDeterminantIntegrandC γ w ρ
        (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
        (m + ρ / 2 * ∑ i, w i) sc Γ b bL q k₀ torusLift (1 ⊗ₖ Γ)
        (blockMeanUnits (torusCoarse L N') (expPhaseC q
          (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A)) X' Z A)
        (Set.Ioi 0) := by
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_coarseDetC_eq_mul_exp_sum_localDeterminantC_coarseTransportMap γ w ρ hn hγ hγγ hw hρ
      hw0 L hL hb₀ hb₀₁ hbL (s := s)
  refine ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, fun b hb₀b hbb₁ N' k₀ _ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK
    hdvd hodd
    hN3 hsc κ' _ _ X' Kc hX' r hr q t A hG h1 h2 h3 h4 ↦ ?_⟩
  have hdvd' : L ^ k₀ ∣ sc := (dvd_mul_left (L ^ k₀) L).trans hdvd
  have hLM : 4 * L < sc / L ^ k₀ := by
    refine Nat.lt_of_mul_lt_mul_left (a := L ^ k₀) ?_
    rw [Nat.mul_div_cancel' hdvd']
    have e : L ^ k₀ * (4 * L) = 4 * (L * L ^ k₀) := by ring
    omega
  have ht : 0 ≤ t := by
    obtain ⟨-, B₁, -, -, hB₁, -⟩ := hG
    exact (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _)).trans (hB₁ ⟨0, 0⟩)
  obtain ⟨A₀, ν, hA₀, hA⟩ := hG.exists_abs_sub_gradient_le hNK hdvd' (Nat.cast_le.2 (by omega))
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have h1' : CV * (|q| * ((((L ^ k₀ : ℕ) : ℝ) + (n + 1) * L ^ (k₀ + 1)) *
      (t / (L ^ k₀ : ℕ)))) * C ≤ 1 / 2 := by
    refine le_of_eq_of_le ?_ h1
    push_cast
    field_simp
    ring
  have hℓ0 : ((L ^ k₀ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero k₀ (NeZero.ne L)
  exact hspec b hb₀b hbb₁ N' k₀ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr q A
    A₀ ν _ _
    (div_nonneg ht (Nat.cast_nonneg _)) hA₀ hA h1'
    (le_of_eq_of_le (by push_cast; field_simp; ring) h2)
    (le_of_eq_of_le (by push_cast; field_simp; ring) h3)
    (le_of_eq_of_le (by rw [Nat.cast_div hdvd' hℓ0]; push_cast; field_simp; ring) h4)

/-- **FBM1 Proposition 6.1, the first identity of eq:local-determinant-quotient, on `G̃_k` at
FBM1's parameters** (QED3.tex 31a47c5: `G̃_k` l.7205–7218 with the positive exponent `ε`; the
charge ceiling `\bar e_0`, fixed after the constants, l.6251–6252 and l.7256–7258; `M` chosen
large after the constants, `eq:constants-M` l.20909–20918; `prop:local-determinant-expansion`
l.8280): there are a charge ceiling `ē₀ > 0` and a threshold `M₀` for the cube side
`M = sc / L^{k₀}`, both fixed before `k₀` and `M`, such that for every `k₀`, every `M ≥ M₀` and
every charge `0 < e ≤ ē₀`, every connection `A` of `G̃_k` with bound `e^{-1+ε}`
(`IsLocallyGaugeBounded (L^{k₀}) (L N') M (5 M) (e^{-1+ε})`, closed bounds, `11 M` enlargements)
has `F_∞(A)` invertible, `δZ_{k₀}(A) = e^{c_k^d n_k + ∑_Z Ẽ_{k₀}(Z, A)}` and every integral
`Ẽ_{k₀}(Z, A)` absolutely convergent (l.8281–8282) at `q = e`. The
smallness conditions of `exists_coarseDetC_eq_exp_sum_localDeterminantC_of_isLocallyGaugeBounded`
(at the activity radius `r = 1`) involve `e · e^{-1+ε} = e^ε`, `e^{ϑ / L^{k₀}} ≤ e^ϑ` and
`C_C / M` only. The constants are uniform in
`b ∈ [b₀, b₁]` (quantified after them; smallness conditions at `b₁`). -/
theorem exists_chargeCeiling_coarseDetC_eq_exp_sum_localDeterminantC (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∃ M₀ : ℝ,
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ (N' k₀ : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc → M₀ ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ')
        (e : ℝ), 0 < e → e ≤ ē₀ →
      ∀ A : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ,
      IsLocallyGaugeBounded (L ^ k₀) (L * N') (sc / L ^ k₀) ((5 * (sc / L ^ k₀) : ℕ) : ℝ)
        (e ^ (-1 + ε)) (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
      IsUnit (blockedChamberDiracC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (m + ρ / 2 * ∑ i, w i)
          (expLinkC e A) (1 ⊗ₖ Γ)
          (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k₀) (L * N') v.1)
            (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A) *
              blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
                torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A))
          (blockLiftUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
            torusCoarse (L ^ k₀) (L * N') v.1)
            (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A) *
              blockMeanUnits (torusCoarse L N') (expPhaseC e
                (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A) *
              blockAverageUnits (fun v : _ × SignedPerm (Fin (n + 1)) ↦
                torusCoarse (L ^ k₀) (L * N') v.1)
                (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift) A))
          (fun _ ↦ ((((L ^ k₀ : ℕ) : ℝ)⁻¹ * b : ℝ) : ℂ))).det ∧
      coarseDetC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (m + ρ / 2 * ∑ i, w i)
          (torusCoarse (L ^ k₀) (L * N')) Γ (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
          b bL ((L ^ k₀ : ℕ) : ℝ)⁻¹ e L k₀ torusLift A =
        Complex.exp (((Fintype.card s * ((1 - ((L : ℝ) ^ (n + 1))⁻¹) * Real.log b +
          ((L : ℝ) ^ (n + 1))⁻¹ * Real.log (b + bL)) * ((L * N' : ℕ) : ℝ) ^ (n + 1) : ℝ) : ℂ) +
          ∑ Z : Finset κ', localDeterminantC γ w ρ
            (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
            (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀ torusLift (1 ⊗ₖ Γ)
            (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A)) X' Z A) ∧
      ∀ Z : Finset κ', MeasureTheory.IntegrableOn (localDeterminantIntegrandC γ w ρ
        (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
        (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀ torusLift (1 ⊗ₖ Γ)
        (blockMeanUnits (torusCoarse L N') (expPhaseC e
          (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A)) X' Z A)
        (Set.Ioi 0) := by
  have hb₁ : 0 < b₁ := hb₀.trans_le hb₀₁
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_coarseDetC_eq_exp_sum_localDeterminantC_of_isLocallyGaugeBounded γ w ρ hn hγ hγγ hw hρ
      hw0 L hL hb₀ hb₀₁ hbL (s := s)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ,
      (Fintype.card s : ℝ) * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) = c₁ := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [← hc₁]; positivity
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, Real.exp ϑ * (2 * c₁) + 4 * b₁ * ((1 + Fintype.card s) / 2 *
      (2 * (Real.exp (ϑ * ((n + 1) * L)) * (4 * ((n + 1) * L))))) = K₀ := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [← hK₀]; positivity
  have hKC : 0 ≤ K₀ * C := mul_nonneg hK₀0 hC
  have hKC' : (0 : ℝ) ≤ 2 ^ (n + 3) * (K₀ * C) := by positivity
  have hVC : 0 ≤ CV * C * (1 + (n + 1) * L) := by positivity
  have hnL : (0 : ℝ) ≤ (n + 1) * L := by positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, 2 * (CV * C * (1 + (n + 1) * L)) + 2 * (2 * ((n + 1) * L)) +
      4 * (K₀ * C) + 4 * (2 ^ (n + 3) * (K₀ * C)) + 1 = D := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [← hD]; positivity
  refine ⟨D⁻¹ ^ ε⁻¹, Real.rpow_pos_of_pos (inv_pos.2 hD0) _, 4 * (2 ^ (n + 3) * CC * C) + 1,
    fun b hb₀b hbb₁ N' k₀ _ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM κ' _ _ X' e he he₀ A
      hG ↦ ?_⟩
  have hu : |e| * e ^ (-1 + ε) = e ^ ε := by
    rw [abs_of_pos he, ← Real.rpow_one_add' (y := -1 + ε) he.le (by simp [hε.ne']),
      add_neg_cancel_left]
  have huD : e ^ ε ≤ D⁻¹ :=
    (Real.rpow_le_rpow he.le he₀ hε.le).trans (Real.rpow_inv_rpow (inv_pos.2 hD0).le hε.ne').le
  have hℓ : (1 : ℝ) ≤ (L ^ k₀ : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_ne_zero k₀ (NeZero.ne L))
  have hexp : Real.exp (ϑ / (L ^ k₀ : ℕ)) ≤ Real.exp ϑ :=
    Real.exp_le_exp.2 (div_le_self hϑ.le hℓ)
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Real.exp (ϑ / (L ^ k₀ : ℕ)) * (2 * |e| * e ^ (-1 + ε) * c₁) +
      4 * b₁ * ((1 + Fintype.card s) / 2 * (2 * (Real.exp (ϑ * ((n + 1) * L)) *
        (4 * |e| * ((n + 1) * L * e ^ (-1 + ε)))))) = Y := ⟨_, rfl⟩
  have hYK : Y ≤ D⁻¹ * K₀ := by
    have e₁ : 2 * |e| * e ^ (-1 + ε) * c₁ = 2 * c₁ * e ^ ε := by rw [← hu]; ring
    have e₂ : 4 * |e| * ((n + 1) * L * e ^ (-1 + ε)) = 4 * ((n + 1) * L) * e ^ ε := by
      rw [← hu]; ring
    have h₁ := mul_le_mul_of_nonneg_right hexp
      (by positivity : 0 ≤ 2 * c₁ * e ^ ε)
    have h₂ : e ^ ε * K₀ ≤ D⁻¹ * K₀ := mul_le_mul_of_nonneg_right huD hK₀0
    rw [← hY, e₁, e₂, ← hK₀]
    rw [← hK₀] at h₂
    linarith
  have hM0 : (0 : ℝ) < (sc / L ^ k₀ : ℕ) := lt_of_lt_of_le (by positivity) hM
  refine hspec b hb₀b hbb₁ N' k₀ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X'
    (univ.sup fun k ↦ #(X' k)) (fun k ↦ le_sup (f := fun k ↦ #(X' k)) (mem_univ k)) 1 le_rfl e
    (e ^ (-1 + ε)) A hG ?_ ?_ ?_ ?_
  · calc CV * C * (|e| * ((1 + (n + 1) * L) * e ^ (-1 + ε)))
        = CV * C * (1 + (n + 1) * L) * e ^ ε := by rw [← hu]; ring
      _ ≤ CV * C * (1 + (n + 1) * L) * D⁻¹ := by gcongr
      _ ≤ 1 / 2 := by
        rw [mul_inv_le_iff₀ hD0, ← hD]
        linarith
  · calc 2 * |e| * ((n + 1) * L * e ^ (-1 + ε)) = 2 * ((n + 1) * L) * e ^ ε := by
          rw [← hu]; ring
      _ ≤ 2 * ((n + 1) * L) * D⁻¹ := by gcongr
      _ ≤ 1 := by
        rw [mul_inv_le_iff₀ hD0, ← hD]
        linarith
  · rw [hc₁, hY]
    calc Y * (2 * C) ≤ D⁻¹ * K₀ * (2 * C) := by gcongr
      _ = 2 * (K₀ * C) * D⁻¹ := by ring
      _ ≤ 1 / 2 := by
        rw [mul_inv_le_iff₀ hD0, ← hD]
        linarith
  · rw [hc₁, hY, one_pow, mul_one]
    calc (2 : ℝ) ^ (n + 3) * (CC / (sc / L ^ k₀ : ℕ) + Y) * C
        = 2 ^ (n + 3) * CC * C / (sc / L ^ k₀ : ℕ) + 2 ^ (n + 3) * (Y * C) := by ring
      _ ≤ 1 / 4 + 1 / 4 := by
        refine add_le_add ?_ ?_
        · rw [div_le_iff₀ hM0]
          linarith
        · calc (2 : ℝ) ^ (n + 3) * (Y * C) ≤ 2 ^ (n + 3) * (D⁻¹ * K₀ * C) := by gcongr
            _ = 2 ^ (n + 3) * (K₀ * C) * D⁻¹ := by ring
            _ ≤ 1 / 4 := by
              rw [mul_inv_le_iff₀ hD0, ← hD]
              linarith
      _ = 1 / 2 := by norm_num

/-- **Threshold bookkeeping**: `a r^k + 1 ≤ (a + 1) r^k` for `0 ≤ a` and `1 ≤ r` (a
threshold `a r^k + 1` is implied by the threshold `(a + 1) r^k`, whose constant `a + 1` is fixed
before `r` and `k`). -/
theorem add_one_le_add_one_mul_pow {a r : ℝ} (ha : 0 ≤ a) (hr : 1 ≤ r) (k : ℕ) :
    a * r ^ k + 1 ≤ (a + 1) * r ^ k := by
  have h := one_le_pow₀ (n := k) hr
  have h' := mul_nonneg ha (zero_le_one.trans h)
  rw [add_mul, one_mul]
  linarith only [h, h']

/-- **Threshold bookkeeping**: a threshold `max a b · e^t ≤ x` gives `a · e^t ≤ x`. -/
theorem mul_exp_le_of_max_mul_exp_le_left {a b t x : ℝ} (h : max a b * Real.exp t ≤ x) :
    a * Real.exp t ≤ x :=
  (mul_le_mul_of_nonneg_right (le_max_left a b) (Real.exp_pos t).le).trans h

/-- **Threshold bookkeeping**: a threshold `max a b · e^t ≤ x` gives `b · e^t ≤ x`. -/
theorem mul_exp_le_of_max_mul_exp_le_right {a b t x : ℝ} (h : max a b * Real.exp t ≤ x) :
    b * Real.exp t ≤ x :=
  (mul_le_mul_of_nonneg_right (le_max_right a b) (Real.exp_pos t).le).trans h

/-- **Threshold bookkeeping**: a threshold `a · e^t ≤ x` with `0 ≤ t` and `0 ≤ x` gives
`a ≤ x` (a rate-free threshold is implied by the rate-weighted one). -/
theorem le_of_mul_exp_le {a t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) (h : a * Real.exp t ≤ x) :
    a ≤ x := by
  rcases le_or_gt a 0 with ha | ha
  · exact ha.trans hx
  · exact (le_mul_of_one_le_right ha.le (Real.one_le_exp ht)).trans h

/-- **Input of `exists_chargeCeiling_coarseDetC_div_eq_exp_sum_symmetrizedTerm` and
`exists_chargeCeiling_norm_localDeterminantC_le_exp_size`, hence of the corrected finals**: the
reduction of FBM1 Proposition 6.1 (analyticity and the activity bound) on `G̃_k` at FBM1's
parameters (carrier constants, periodic boundary; NOT the source statement; QED3.tex
31a47c5 `prop:local-determinant-expansion` l.8280–8286; `G̃_k`
l.7207–7218 with the positive exponent `ε`; the charge ceiling `\bar e_0` l.6251–6252 and
l.7256–7258; `M` large after the constants, `eq:constants-M` l.20909–20918): there are a constant
`C` and a threshold constant `M₀` such that for every activity radius `r ≥ 1` and every bound
`K_c` on the number of polymers per cube there is a charge ceiling `ē₀ > 0` with the following
property. For every `k₀`, every `M = sc / L^{k₀} ≥ M₀ r^{K_c}` (the parametrix smallness
`2^{n+3} r^{K_c} C_C C / M ≤ 1/4`, `M₀ = 2^{n+5} C_C C + 1`, `add_one_le_add_one_mul_pow`; FBM1's
`q(r^{K_c}) ≤ 1/2`, eq:weakened-walk-contraction l.7516–7520), every charge `0 < e ≤ ē₀`, every
connection
`A` of `G̃_k` with bound `e^{-1+ε}` (`IsLocallyGaugeBounded (L^{k₀}) (L N') M (5 M) (e^{-1+ε})`,
closed bounds, `11 M` enlargements) and every polymer `Z`, FBM1's local determinant term
`Ẽ_{k₀}(Z, ·)` at `q = e` is analytic at `A` and
`|Ẽ_{k₀}(Z, A)| ≤ 2π b e (1 + |s|) (#rows(Z) / (ℓ₁^{n+1} |G|)) 2^(n+4) r^{K_c} C r^{-#Z}`
(`|G|` signed permutations; `#rows(Z) / ℓ₁^{n+1}` counts unit blocks). Proof: the real part `A₀`
and the potentials of `IsLocallyGaugeBounded.exists_abs_sub_gradient_le` (`θ₀ = e^{-1+ε}/L^{k₀}`)
and `exists_analyticOnNhd_localDeterminantC_coarseTransportMap_of_gauge` on the ball of radius
`θ₁ = 2 θ₀`, which contains `A`; its conditions involve `e^ε`, `e^{ϑ / L^{k₀}} ≤ e^ϑ` and
`C_C / M` only. The constants are uniform in
`b ∈ [b₀, b₁]` (quantified after them; smallness conditions at `b₁`). -/
theorem exists_chargeCeiling_analyticAt_localDeterminantC (hn : 1 ≤ n)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℝ, ∀ r : ℝ, 1 ≤ r → ∀ Kc : ℕ, ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ (N' k₀ : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc → M₀ * r ^ Kc ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
      ∀ (κ' : Type) [Fintype κ'] [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ'),
      (∀ k, #(X' k) ≤ Kc) → ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ A : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ,
      IsLocallyGaugeBounded (L ^ k₀) (L * N') (sc / L ^ k₀) ((5 * (sc / L ^ k₀) : ℕ) : ℝ)
        (e ^ (-1 + ε)) (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
      ∀ Z : Finset κ',
      ‖localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N'))
          L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀ torusLift (1 ⊗ₖ Γ)
          (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A)) X' Z A‖ ≤
        2 * Real.pi * b * (Real.exp 1 * (1 + Fintype.card s) /
          (((L ^ k₀ : ℕ) : ℝ) ^ (n + 1) * Fintype.card (SignedPerm (Fin (n + 1))))) *
          (#(blockedRowSupport (s := s) (N := L ^ k₀ * (L * N')) sc X' Z) *
            (2 ^ (n + 4) * r ^ Kc * C / r ^ #Z)) ∧
      AnalyticAt ℂ (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
          torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B)) X' Z B) A ∧
      ∀ y : ℝ, (weightedRowNorm (expWeight (ϑ / (L ^ k₀ : ℕ))
          (fun x x' : ((Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin (n + 1))) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedPropagatorAtC γ w ρ (torusCast (L ^ k₀ * (L * N')))
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
            torusLift (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A)) X' Z A y) :
            ℝ) ≤ 2 ^ (n + 4) * r ^ Kc * (C * (L ^ k₀ : ℕ)) / r ^ #Z := by
  have hb₁ : 0 < b₁ := hb₀.trans_le hb₀₁
  obtain ⟨ϑ, hϑ, C, hC, CV, hCV, CC, hCC, hspec⟩ :=
    exists_analyticOnNhd_localDeterminantC_coarseTransportMap_of_gauge γ w ρ hn hγ hγγ hw hρ
      hw0 L hL hb₀ hb₀₁ hbL (s := s)
  refine ⟨ϑ, hϑ, C, hC, 4 * (2 ^ (n + 3) * CC * C) + 1, fun r hr Kc ↦ ?_⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ,
      (Fintype.card s : ℝ) * (|w (Fin.last (n + 1))| / 2 * (|ρ| + 1)) = c₁ := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [← hc₁]; positivity
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, Real.exp ϑ * (2 * c₁) + 4 * b₁ * ((1 + Fintype.card s) / 2 *
      (2 * (Real.exp (ϑ * ((n + 1) * L)) * (4 * ((n + 1) * L))))) = K₀ := ⟨_, rfl⟩
  have hK₀0 : 0 ≤ K₀ := by rw [← hK₀]; positivity
  have hKC : 0 ≤ K₀ * C := mul_nonneg hK₀0 hC
  have hrKC : (0 : ℝ) ≤ 2 ^ (n + 3) * r ^ Kc * (K₀ * C) := by positivity
  have hVC : 0 ≤ CV * C * (1 + (n + 1) * L) := by positivity
  have hnL : (0 : ℝ) ≤ (n + 1) * L := by positivity
  obtain ⟨D, hD⟩ : ∃ D : ℝ, 2 * (CV * C * (1 + (n + 1) * L)) + 4 * ((n + 1) * L) +
      8 * (K₀ * C) + 8 * (2 ^ (n + 3) * r ^ Kc * (K₀ * C)) + 1 = D := ⟨_, rfl⟩
  have hD0 : 0 < D := by rw [← hD]; positivity
  refine ⟨D⁻¹ ^ ε⁻¹, Real.rpow_pos_of_pos (inv_pos.2 hD0) _, fun b hb₀b hbb₁ N' k₀ _ Γ hΓ hΓΓ m
    hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM κ' _ _ X' hX' e he he₀ A hG Z ↦ ?_⟩
  replace hM : 4 * (2 ^ (n + 3) * r ^ Kc * CC * C) + 1 ≤ ((sc / L ^ k₀ : ℕ) : ℝ) := by
    have h := add_one_le_add_one_mul_pow (a := 4 * (2 ^ (n + 3) * CC * C)) (by positivity) hr Kc
    exact (le_of_eq_of_le (by ring) h).trans hM
  have hb : 0 < b := hb₀.trans_le hb₀b
  have hdvd' : L ^ k₀ ∣ sc := (dvd_mul_left (L ^ k₀) L).trans hdvd
  have hLM : 4 * L < sc / L ^ k₀ := by
    refine Nat.lt_of_mul_lt_mul_left (a := L ^ k₀) ?_
    rw [Nat.mul_div_cancel' hdvd']
    have e : L ^ k₀ * (4 * L) = 4 * (L * L ^ k₀) := by ring
    omega
  obtain ⟨A₀, ν, hA₀, hA⟩ := hG.exists_abs_sub_gradient_le hNK hdvd' (Nat.cast_le.2 (by omega))
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hℓ0 : ((L ^ k₀ : ℕ) : ℝ) ≠ 0 := by exact_mod_cast pow_ne_zero k₀ (NeZero.ne L)
  have hℓ : (0 : ℝ) < (L ^ k₀ : ℕ) := by exact_mod_cast pow_pos (NeZero.pos L) k₀
  have hsc0 : (sc : ℝ) ≠ 0 := by exact_mod_cast (show sc ≠ 0 by omega)
  have ht : 0 < e ^ (-1 + ε) := Real.rpow_pos_of_pos he _
  have hu : |e| * e ^ (-1 + ε) = e ^ ε := by
    rw [abs_of_pos he, ← Real.rpow_one_add' (y := -1 + ε) he.le (by simp [hε.ne']),
      add_neg_cancel_left]
  have huD : e ^ ε ≤ D⁻¹ :=
    (Real.rpow_le_rpow he.le he₀ hε.le).trans (Real.rpow_inv_rpow (inv_pos.2 hD0).le hε.ne').le
  have hexp : Real.exp (ϑ / (L ^ k₀ : ℕ)) ≤ Real.exp ϑ :=
    Real.exp_le_exp.2 (div_le_self hϑ.le (by exact_mod_cast hℓ))
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Real.exp (ϑ / (L ^ k₀ : ℕ)) * (2 * |e| * e ^ (-1 + ε) * c₁) +
      4 * b₁ * ((1 + Fintype.card s) / 2 * (2 * (Real.exp (ϑ * ((n + 1) * L)) *
        (4 * |e| * ((n + 1) * L * e ^ (-1 + ε)))))) = Y := ⟨_, rfl⟩
  have hYK : Y ≤ D⁻¹ * K₀ := by
    have e₁ : 2 * |e| * e ^ (-1 + ε) * c₁ = 2 * c₁ * e ^ ε := by rw [← hu]; ring
    have e₂ : 4 * |e| * ((n + 1) * L * e ^ (-1 + ε)) = 4 * ((n + 1) * L) * e ^ ε := by
      rw [← hu]; ring
    have h₁ := mul_le_mul_of_nonneg_right hexp
      (by positivity : 0 ≤ 2 * c₁ * e ^ ε)
    have h₂ : e ^ ε * K₀ ≤ D⁻¹ * K₀ := mul_le_mul_of_nonneg_right huD hK₀0
    rw [← hY, e₁, e₂, ← hK₀]
    rw [← hK₀] at h₂
    linarith
  have hM0 : (0 : ℝ) < (sc / L ^ k₀ : ℕ) := lt_of_lt_of_le (by positivity) hM
  have H := hspec b hb₀b hbb₁ N' k₀ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc κ' X' Kc hX' r hr
    e A₀ ν
    (e ^ (-1 + ε) / (L ^ k₀ : ℕ)) (2 * e ^ (-1 + ε) / (L ^ k₀ : ℕ)) (by positivity) hA₀ ?_ ?_ ?_
    ?_ Z
  · have hmem : ∀ l, ‖A l - A₀ l‖ < 2 * e ^ (-1 + ε) / (L ^ k₀ : ℕ) := fun l ↦
      (hA l).trans_lt ((div_lt_div_iff_of_pos_right hℓ).2 (by linarith))
    refine ⟨(H.1 A hmem).trans_eq ?_, H.2.1 A hmem, H.2.2 A hmem⟩
    field_simp
  · calc _ = CV * C * (1 + (n + 1) * L) * (|e| * e ^ (-1 + ε)) := by
          push_cast; field_simp; ring
      _ ≤ CV * C * (1 + (n + 1) * L) * D⁻¹ := by rw [hu]; gcongr
      _ ≤ 1 / 2 := by
        rw [mul_inv_le_iff₀ hD0, ← hD]
        linarith
  · calc _ = 4 * ((n + 1) * L) * (|e| * e ^ (-1 + ε)) := by push_cast; field_simp; ring
      _ ≤ 4 * ((n + 1) * L) * D⁻¹ := by rw [hu]; gcongr
      _ ≤ 1 := by
        rw [mul_inv_le_iff₀ hD0, ← hD]
        linarith
  · calc _ = 4 * C * Y := by rw [hc₁, ← hY]; push_cast; field_simp; ring
      _ ≤ 4 * C * (D⁻¹ * K₀) := by gcongr
      _ = 4 * (K₀ * C) * D⁻¹ := by ring
      _ ≤ 1 / 2 := by
        rw [mul_inv_le_iff₀ hD0, ← hD]
        linarith
  · calc _ = 2 ^ (n + 3) * r ^ Kc * CC * C / ((sc / L ^ k₀ : ℕ) : ℝ) +
          2 * (2 ^ (n + 3) * r ^ Kc * (Y * C)) := by
          rw [hc₁, ← hY, Nat.cast_div hdvd' hℓ0]; push_cast; field_simp; ring
      _ ≤ 1 / 4 + 1 / 4 := by
        refine add_le_add ?_ ?_
        · rw [div_le_iff₀ hM0]
          linarith
        · calc 2 * (2 ^ (n + 3) * r ^ Kc * (Y * C))
              ≤ 2 * (2 ^ (n + 3) * r ^ Kc * (D⁻¹ * K₀ * C)) := by gcongr
            _ = 2 * (2 ^ (n + 3) * r ^ Kc * (K₀ * C)) * D⁻¹ := by ring
            _ ≤ 1 / 4 := by
              rw [mul_inv_le_iff₀ hD0, ← hD]
              linarith
      _ = 1 / 2 := by norm_num

end DeltaZ

section GaugeTransport

open ZMod LatticeGauge LatticeGauge.Abelian Complex
open scoped Kronecker

variable {n : ℕ} {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)

/-- **FBM1 Proposition 6.1, gauge invariance of `Ẽ_{k₀}(Z, ·)` at FBM1's objects** (QED3.tex
31a47c5 `prop:local-determinant-expansion` l.8288–8289, proof l.8367–8368): on the torus
`(ℤ/L^{k₀} L N')^{n+1}`, a real gauge transformation `A ↦ A - dλ` leaves FBM1's local determinant
term, with the `L`-block projection of the transported coarse mean (`blockMeanUnits` of
`U_A(z', z) = e^{i q τA(z', z)}`), unchanged for every complex connection `A`: the transports of
`dλ` telescope (`coarseTransportMap_gradient`), so the projection paired with `A - dλ` is that of
`A` conjugated by the coarse diagonal `e^{i q λ(c_z)}` (`localDeterminantC_gauge_conj`). -/
theorem localDeterminantC_coarseTransportMap_gauge (L : ℕ) [NeZero L] (N' k₀ : ℕ) [NeZero N']
    (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) (b bL q : ℝ) {K : ℕ} [NeZero K] {κ' : Type*}
    [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (lam : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) → ℝ)
    {A A' : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ}
    (hA : ∀ l, A' l = A l - ((lam ((linkEquiv.symm l).1 +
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
  have hAG : A' = A - fun l ↦ ((lam ((linkEquiv.symm l).1 +
      torusCast (L ^ k₀ * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
        lam (linkEquiv.symm l).1 : ℝ) : ℂ) := funext fun l ↦ hA l
  have hφ : ∀ z : Fin (n + 1) → ZMod (L * N'),
      coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N') A' z =
        coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N') A z -
          ((lam (torusCast (L ^ k₀ * (L * N')) (blockCenter (L ^ k₀) (torusLift z))) -
            lam (torusCast (L ^ k₀ * (L * N')) (blockCenter (L ^ (k₀ + 1))
              (blockIndex L (torusLift z)))) : ℝ) : ℂ) := fun z ↦ by
    rw [hAG, map_sub, Pi.sub_apply, coarseTransportMap_gradient]
  have hctr : ∀ x : Fin (n + 1) → ZMod (L ^ k₀ * (L * N')),
      blockIndex (L ^ k₀) (torusLift x) = torusLift (torusCoarse (L ^ k₀) (L * N') x) :=
    fun x ↦ blockIndex_torusLift_eq_torusLift_torusCoarse x
  have e1 : ∀ z₁ z₂ : ℂ, (Complex.exp z₁)⁻¹ * Complex.exp z₂ = Complex.exp (z₂ - z₁) :=
    fun z₁ z₂ ↦ by rw [Complex.exp_sub, div_eq_inv_mul]
  have e2 : ∀ a₁ a₂ a₃ c : ℂ, Complex.exp a₁ * (Complex.exp a₂ * c) * Complex.exp a₃ =
      Complex.exp (a₂ + a₁ + a₃) * c := fun a₁ a₂ a₃ c ↦ by
    rw [Complex.exp_add, Complex.exp_add]
    ring
  refine localDeterminantC_gauge_conj γ w ρ (fun μ ↦ torusCast_single _ μ) hsurj L (L ^ k₀) M sc
    Γ b bL q k₀ (torusCast_torusLift _) (fun x x' h ↦ by rw [hctr, hctr, h])
    (fun e e' h ↦ by
      by_contra h'
      exact h (by rw [kronecker_apply, one_apply_ne h', zero_mul]))
    X' Z lam (fun x x' σ σ' ↦ ?_) hA
  simp only [blockMeanUnits, of_apply]
  split_ifs with h
  · have hc' : blockIndex L (torusLift (torusCoarse (L ^ k₀) (L * N') x)) =
        blockIndex L (torusLift (torusCoarse (L ^ k₀) (L * N') x')) := by
      rw [blockIndex_torusLift_eq_torusLift_torusCoarse,
        blockIndex_torusLift_eq_torusLift_torusCoarse, h.1]
    rw [hctr x, hctr x', Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, coe_expPhaseC,
      coe_expPhaseC, coe_expPhaseC, coe_expPhaseC, hφ, hφ, hc', e1, e1, e2]
    congr 2
    push_cast
    ring
  · simp

/-- **FBM1 Proposition 6.1, gauge invariance of `E^d_{k₀}(Z, ·)` at FBM1's objects** (QED3.tex
31a47c5 l.8288–8289): `E^d = symmetrizedTerm Ẽ_{k₀}(Z, ·)` is invariant under every real gauge
transformation `A ↦ A - dλ`, the four arguments `A`, `-A`, `Ā`, `-Ā` moving by the real gauges
`λ`, `-λ`, `λ`, `-λ` (`localDeterminantC_coarseTransportMap_gauge`). -/
theorem symmetrizedTerm_localDeterminantC_coarseTransportMap_gauge (L : ℕ) [NeZero L]
    (N' k₀ : ℕ) [NeZero N'] (M : ℝ) (sc : ℕ) (Γ : Matrix s s ℂ) (b bL q : ℝ) {K : ℕ} [NeZero K]
    {κ' : Type*} [DecidableEq κ'] (X' : (Fin (n + 1) → ZMod K) → Finset κ') (Z : Finset κ')
    (lam : (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) → ℝ)
    {A A' : CubicalCell (Fin (n + 1) → ZMod (L ^ k₀ * (L * N'))) (Fin (n + 1)) 1 → ℂ}
    (hA : ∀ l, A' l = A l - ((lam ((linkEquiv.symm l).1 +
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
      (h : ∀ l, a' l = a l - ((lam' ((linkEquiv.symm l).1 +
        torusCast (L ^ k₀ * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
          lam' (linkEquiv.symm l).1 : ℝ) : ℂ)) ↦
    localDeterminantC_coarseTransportMap_gauge γ w ρ L N' k₀ M sc Γ b bL q X' Z lam' h
  have hs : ∀ l, (star A') l = (star A) l - ((lam ((linkEquiv.symm l).1 +
      torusCast (L ^ k₀ * (L * N')) (Pi.single (linkEquiv.symm l).2 1)) -
        lam (linkEquiv.symm l).1 : ℝ) : ℂ) := fun l ↦ by
    rw [Pi.star_apply, Pi.star_apply, hA l, star_sub, Complex.star_def, Complex.conj_ofReal]
  simp only [symmetrizedTerm]
  rw [hD lam A A' hA, hD (-lam) (-A) (-A') (fun l ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, hA l, Pi.neg_apply, Pi.neg_apply]
      push_cast
      ring),
    hD lam (star A) (star A') hs, hD (-lam) (-star A) (-star A') (fun l ↦ by
      rw [Pi.neg_apply, Pi.neg_apply, hs l, Pi.neg_apply, Pi.neg_apply]
      push_cast
      ring)]

end GaugeTransport

section Rows

open LatticeGauge LatticeGauge.LargeField

variable {n : ℕ} {s : Type*} [Fintype s]

/-- **The rows of a polymer propagator at FBM1's parameter cubes** (QED3.tex 31a47c5 l.8300–8302:
`N_y(X)` "is supported on the unit sites of `X`"): at `X'_k = □_k^{~1}` (`cubeNeighbours`, the
walk cubes with their one-layer neighbourhoods, l.7474–7476) on the torus of side `N = sc K`,
every row of `S(Z)` lies over a site of a cube of `Z` (`mem_cubeSites_of_cosCubePartition_ne_zero`
and `k ∈ □_k^{~1} ⊆ Z`), so `#rows(Z) ≤ sc^{n+1} #Z |G| |s|` (`ncard_preimage_cubeIndex`; `|G|`
signed permutations). -/
theorem card_blockedRowSupport_cubeNeighbours_le {N K sc : ℕ} [NeZero N] [NeZero K]
    (hNK : sc * K = N) (Z : Finset (Fin (n + 1) → ZMod K)) :
    #(blockedRowSupport (s := s) (N := N) sc (fun k ↦ cubeNeighbours k) Z) ≤
      sc ^ (n + 1) * #Z * Fintype.card (SignedPerm (Fin (n + 1))) * Fintype.card s := by
  have hsc : 0 < sc := Nat.pos_of_ne_zero fun h ↦ NeZero.ne N (by rw [← hNK, h, zero_mul])
  have hsub : blockedRowSupport (s := s) (N := N) sc (fun k ↦ cubeNeighbours k) Z ⊆
      ((univ.filter fun x : Fin (n + 1) → ZMod N ↦ cubeIndex sc K x ∈ Z) ×ˢ univ) ×ˢ univ := by
    intro a ha
    simp only [blockedRowSupport, mem_filter, mem_univ, true_and] at ha
    obtain ⟨k, hk, hx⟩ := ha
    have h := mem_cubeSites_of_cosCubePartition_ne_zero hNK hsc hx (R := 0) (by omega)
      (by rw [ZMod.torusSupDist_self])
    simp only [mem_product, mem_filter, mem_univ, true_and, and_true]
    exact hk h
  have hT : #(univ.filter fun x : Fin (n + 1) → ZMod N ↦ cubeIndex sc K x ∈ Z) =
      sc ^ (n + 1) * #Z := by
    have h := ncard_preimage_cubeIndex (ι := Fin (n + 1)) (m := N) (s := sc) (N := K) hNK.symm
      (Z : Set (Fin (n + 1) → ZMod K))
    rw [Set.ncard_coe_finset, Fintype.card_fin] at h
    rw [← h, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp
  refine (card_le_card hsub).trans_eq ?_
  rw [card_product, card_product, hT, card_univ, card_univ]

/-- **The polymer-size form of the activity bound** (the arithmetic of QED3.tex 31a47c5
eq:local-determinant-bound): with walk decay `r = e^{κ+2}`, `κ ≥ 0`, at most
`sc^{n+1} |G| |s|` rows per cube of `Z` and a size `d ≤ #Z - 1`, the activity bound
`2π b (e (1 + |s|) / (ℓ^{n+1} |G|)) #rows 2^(n+4) r^{K_c} C r^{-#Z}` of
`exists_chargeCeiling_analyticAt_localDeterminantC` is at most
`2π b e (1 + |s|) |s| 2^(n+4) r^{K_c} C M^{n+1} e^{-(κ+1) d}`, `M = sc / ℓ` (`ℓ ∣ sc`). -/
theorem le_mul_pow_mul_exp_neg_of_card_rows_le {Kc nZ rows sc ℓ : ℕ} {κ d b C S G : ℝ}
    (hκ : 0 ≤ κ) (hb : 0 ≤ b) (hC : 0 ≤ C) (hS : 0 ≤ S) (hG : 0 < G) (hℓ : ℓ ∣ sc)
    (hℓ0 : ℓ ≠ 0) (hrows : (rows : ℝ) ≤ sc ^ (n + 1) * nZ * G * S) (hd : d ≤ nZ - 1) :
    2 * Real.pi * b * (Real.exp 1 * (1 + S) / ((ℓ : ℝ) ^ (n + 1) * G)) *
        (rows * (2 ^ (n + 4) * Real.exp (κ + 2) ^ Kc * C / Real.exp (κ + 2) ^ nZ)) ≤
      2 * Real.pi * b * Real.exp 1 * (1 + S) * S * 2 ^ (n + 4) * Real.exp (κ + 2) ^ Kc * C *
        ((sc / ℓ : ℕ) : ℝ) ^ (n + 1) * Real.exp (-((κ + 1) * d)) := by
  have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero hℓ0
  have hsc : (sc : ℝ) = ℓ * ((sc / ℓ : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hℓ]
  have hpow : Real.exp (κ + 2) ^ nZ = Real.exp ((κ + 2) * nZ) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  have hnZ : (nZ : ℝ) ≤ Real.exp (-((κ + 1) * d)) * Real.exp ((κ + 2) * nZ) := by
    rw [← Real.exp_add]
    have h1 : (nZ : ℝ) + 1 ≤ Real.exp nZ := Real.add_one_le_exp _
    have h2 : (κ + 1) * d ≤ (κ + 1) * nZ :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    have h3 : Real.exp nZ ≤ Real.exp (-((κ + 1) * d) + (κ + 2) * nZ) :=
      Real.exp_le_exp.2 (by linarith)
    linarith
  have hrows' : (rows : ℝ) / ((ℓ : ℝ) ^ (n + 1) * G) ≤
      ((sc / ℓ : ℕ) : ℝ) ^ (n + 1) * nZ * S := by
    rw [div_le_iff₀ (by positivity)]
    calc (rows : ℝ) ≤ sc ^ (n + 1) * nZ * G * S := hrows
      _ = ((sc / ℓ : ℕ) : ℝ) ^ (n + 1) * nZ * S * ((ℓ : ℝ) ^ (n + 1) * G) := by
        rw [hsc]
        ring
  generalize hK : 2 * Real.pi * b * Real.exp 1 * (1 + S) * 2 ^ (n + 4) *
    Real.exp (κ + 2) ^ Kc * C = K
  have hK0 : 0 ≤ K := by rw [← hK]; positivity
  generalize hM : ((sc / ℓ : ℕ) : ℝ) = M at hrows' ⊢
  have hM0 : 0 ≤ M := by rw [← hM]; positivity
  calc _ = K * ((rows : ℝ) / ((ℓ : ℝ) ^ (n + 1) * G)) / Real.exp ((κ + 2) * nZ) := by
        rw [← hK, ← hpow]
        ring
    _ ≤ K * (M ^ (n + 1) * nZ * S) / Real.exp ((κ + 2) * nZ) := by gcongr
    _ = K * (M ^ (n + 1) * S) * nZ / Real.exp ((κ + 2) * nZ) := by ring
    _ ≤ K * (M ^ (n + 1) * S) * Real.exp (-((κ + 1) * d)) := by
        rw [div_le_iff₀ (Real.exp_pos _), mul_assoc _ (Real.exp _)]
        exact mul_le_mul_of_nonneg_left hnZ (by positivity)
    _ = _ := by
        rw [← hK]
        ring

end Rows

section ComponentNorm

/-! ### FBM1's component sup norms of a polymer propagator

FBM1 bounds `‖1_{Δ_z} S 1_{Δ_{z'}}‖` in the sup operator norm (QED3.tex 31a47c5 l.8243–8253; the
norm `N_γ` l.7142–7143). The carrier bounds the `exp ((ϑ / ℓ₁) d)`-weighted row norm, `d` the
`ℓ¹` distance of fine sites; on unit blocks `Δ_z = torusCoarse ℓ₁ R ⁻¹' {z}` the two agree up to the
block diameter (`sum_norm_le_of_weightedRowNorm_torusCoarse`), and the walk factor `r^{-|X|}`
gives `e^{-κ_w d_M(X)}` (`inv_exp_pow_card_le`). -/

/-- Floor division moves by at most `|δ| / a + 1`. -/
theorem mul_abs_ediv_add_sub_ediv_le {a : ℤ} (ha : 0 < a) (u δ : ℤ) :
    a * |(u + δ) / a - u / a| ≤ |δ| + a := by
  have h₀ := Int.emod_add_mul_ediv u a
  have h₁ := Int.emod_add_mul_ediv (u + δ) a
  have r₀ := Int.emod_nonneg u ha.ne'
  have r₁ := Int.emod_nonneg (u + δ) ha.ne'
  have s₀ := Int.emod_lt_of_pos u ha
  have s₁ := Int.emod_lt_of_pos (u + δ) ha
  have he : a * ((u + δ) / a - u / a) = δ + u % a - (u + δ) % a := by rw [mul_sub]; linarith
  have hm : a * |(u + δ) / a - u / a| = |a * ((u + δ) / a - u / a)| := by
    rw [abs_mul, abs_of_pos ha]
  rw [hm, he, abs_le]
  constructor <;> linarith [le_abs_self δ, neg_abs_le δ]

/-- **Blocks of nearby cubes are nearby**: on `(ℤ/aR)^ι`, the sup distance of the blocks
`torusCoarse a R x`, `torusCoarse a R x'` is at most `d(x, x') / a + 1`. -/
theorem _root_.EuclideanSpace.mul_torusSupDist_torusCoarse_le {ι : Type*} [Fintype ι]
    {a R : ℕ} [NeZero a] [NeZero R] (x x' : ι → ZMod (a * R)) :
    a * ZMod.torusSupDist (torusCoarse a R x) (torusCoarse a R x') ≤
      ZMod.torusSupDist x x' + a := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [ZMod.torusSupDist]
  obtain ⟨μ, hμ⟩ := ZMod.exists_eq_torusSupDist (torusCoarse a R x) (torusCoarse a R x')
  rw [← hμ]
  set n₀ : ι → ℤ := fun i ↦ ((x' i).val : ℤ)
  set n₁ : ι → ℤ := fun i ↦ ((x' i).val : ℤ) + (x i - x' i).valMinAbs
  have hx' : (fun i ↦ (n₀ i : ZMod (a * R))) = x' := funext fun i ↦ by simp [n₀]
  have hx : (fun i ↦ (n₁ i : ZMod (a * R))) = x := funext fun i ↦ by
    simp [n₁, ZMod.coe_valMinAbs]
  have hc := torusCoarse_intCast (L := a) (N' := R) n₁
  have hc' := torusCoarse_intCast (L := a) (N' := R) n₀
  rw [hx] at hc
  rw [hx'] at hc'
  have hk : (((n₁ μ / (a : ℤ) - n₀ μ / (a : ℤ) : ℤ)) : ZMod R) =
      torusCoarse a R x μ - torusCoarse a R x' μ := by
    rw [hc, hc']
    push_cast
    rfl
  have h1 := ZMod.natAbs_valMinAbs_le_natAbs_of_intCast_eq hk
  have ha : (0 : ℤ) < a := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  have h2 := mul_abs_ediv_add_sub_ediv_le ha (n₀ μ) (x μ - x' μ).valMinAbs
  have h3 := ZMod.natAbs_valMinAbs_le_torusSupDist x x' μ
  have h4 : n₀ μ + (x μ - x' μ).valMinAbs = n₁ μ := rfl
  rw [h4] at h2
  zify at h1 h3 ⊢
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at h2
  push_cast at h2
  nlinarith [h1, h2, h3]

/-- **The component sup norm of a block of an operator from its weighted row norm**: if the
`exp ((ϑ / a) d)`-weighted row norm of `S` (`d` the `ℓ¹` distance of the sites `π x` of
`(ℤ/aR)^ι`) is at most `c`, then for every row `x` and block `z'` of side `a`,
`∑_{x' ∈ Δ_{z'}} ‖S x x'‖ ≤ e^ϑ e^{-ϑ d(z, z')} c`, `z` the block of `x` and `d(z, z')` the sup
distance of the blocks (`mul_torusSupDist_torusCoarse_le`). -/
theorem sum_norm_le_of_weightedRowNorm_torusCoarse {ι m : Type*} [Fintype ι] [Fintype m]
    {a R : ℕ} [NeZero a] [NeZero R] (π : m → ι → ZMod (a * R)) {ϑ c : ℝ} (hϑ : 0 ≤ ϑ)
    (S : Matrix m m ℂ)
    (hS : (weightedRowNorm (expWeight (ϑ / a) fun x x' ↦ LatticeGauge.torusDist (π x) (π x'))
      S : ℝ) ≤ c) (x : m) (z' : ι → ZMod R) :
    ∑ x' ∈ univ.filter (fun x' ↦ torusCoarse a R (π x') = z'), ‖S x x'‖ ≤
      Real.exp ϑ * Real.exp (-(ϑ * ZMod.torusSupDist (torusCoarse a R (π x)) z')) * c := by
  set D : ℝ := ((ZMod.torusSupDist (torusCoarse a R (π x)) z' : ℕ) : ℝ) with hD
  have ha : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  set E := Real.exp ϑ * Real.exp (-(ϑ * D)) with hE
  have hw : ∀ x' ∈ univ.filter (fun x' ↦ torusCoarse a R (π x') = z'),
      ‖S x x'‖ ≤ E * (Real.exp (ϑ / a * LatticeGauge.torusDist (π x) (π x')) * ‖S x x'‖) := by
    intro x' hx'
    have hz := (mem_filter.1 hx').2
    have h1 := mul_torusSupDist_torusCoarse_le (π x) (π x')
    rw [hz] at h1
    have h2 := LatticeGauge.torusSupDist_le_torusDist (π x) (π x')
    have h3 : a * D ≤ LatticeGauge.torusDist (π x) (π x') + a := by
      have h1' := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h1'
      linarith
    have h4 : ϑ / a * (a * D - a) ≤ ϑ / a * LatticeGauge.torusDist (π x) (π x') :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hϑ ha.le)
    have e4 : ϑ / a * (a * D - a) = ϑ * D - ϑ := by field_simp
    have h5 : 1 ≤ E * Real.exp (ϑ / a * LatticeGauge.torusDist (π x) (π x')) := by
      rw [hE, ← Real.exp_add, ← Real.exp_add]
      exact Real.one_le_exp (by linarith)
    calc ‖S x x'‖ = 1 * ‖S x x'‖ := (one_mul _).symm
      _ ≤ (E * Real.exp (ϑ / a * LatticeGauge.torusDist (π x) (π x'))) * ‖S x x'‖ :=
          mul_le_mul_of_nonneg_right h5 (norm_nonneg _)
      _ = _ := by ring
  have hrow := NNReal.coe_le_coe.2 (sum_le_weightedRowNorm (w := expWeight (ϑ / a)
    fun x x' ↦ LatticeGauge.torusDist (π x) (π x')) (A := S) x)
  push_cast at hrow
  have hE0 : 0 ≤ E := by positivity
  calc _ ≤ ∑ x' ∈ univ.filter (fun x' ↦ torusCoarse a R (π x') = z'),
        E * (Real.exp (ϑ / a * LatticeGauge.torusDist (π x) (π x')) * ‖S x x'‖) := sum_le_sum hw
    _ ≤ ∑ x', E * (Real.exp (ϑ / a * LatticeGauge.torusDist (π x) (π x')) * ‖S x x'‖) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ by positivity
    _ = E * ∑ x', Real.exp (ϑ / a * LatticeGauge.torusDist (π x) (π x')) * ‖S x x'‖ := by
        rw [mul_sum]
    _ ≤ E * c := mul_le_mul_of_nonneg_left (hrow.trans hS) hE0

/-- **The polymer decay in the linear size**: for a wall-connected polymer `X`,
`(e^{κ})^{-|X|} ≤ e^{-κ} e^{-κ d_M(X)}` (`size_le_card_sub_one`). -/
theorem inv_exp_pow_card_le {K : ℕ} {X : Finset (Fin 3 → ZMod K)}
    (hX : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected) {κ : ℝ} (hκ : 0 ≤ κ) :
    (Real.exp κ ^ #X)⁻¹ ≤ Real.exp (-κ) * Real.exp (-(κ * AbelianGauge.Polymer.size K X)) := by
  have h := AbelianGauge.Polymer.size_le_card_sub_one hX
  rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add, Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left h hκ]

/-- **The source form of a polymer propagator bound** (FBM1's component sup-norm bound
`‖1_{Δ_z} S 1_{Δ_{z'}}‖ ≤ c e^{-γ_w d(z, z') - κ_w d_M(X)}` for the operator `a⁻¹ S`): if the
`exp ((ϑ / a) d)`-weighted row norm of `S` is at most `a c / (e^{κ_w})^{|X|}` for a wall-connected
polymer `X`, then for `0 ≤ γ_w ≤ ϑ`, `γ_w ≤ κ_w` and `c ≥ 0`, every row `x` and block `z'`:
`a⁻¹ ∑_{x' ∈ Δ_{z'}} ‖S x x'‖ ≤ c e^{-γ_w d(z, z') - κ_w d_M(X)}`. The factor `e^{γ_w}` of the
block diameter (`sum_norm_le_of_weightedRowNorm_torusCoarse` at the rate `γ_w`) is absorbed by
the factor `e^{-κ_w}` of `inv_exp_pow_card_le`. -/
theorem inv_mul_sum_norm_le_of_weightedRowNorm_le {m : Type*} [Fintype m] {a R K : ℕ} [NeZero a]
    [NeZero R] (π : m → Fin 3 → ZMod (a * R)) {ϑ γw κw c : ℝ} (hγ0 : 0 ≤ γw) (hγϑ : γw ≤ ϑ)
    (hγκ : γw ≤ κw) (hc : 0 ≤ c) (S : Matrix m m ℂ) {X : Finset (Fin 3 → ZMod K)}
    (hX : ((SimpleGraph.cubeWallGraph (Fin 3) (ZMod K)).induce
      (X : Set (Fin 3 → ZMod K))).Connected)
    (hS : (weightedRowNorm (expWeight (ϑ / a) fun x x' ↦ LatticeGauge.torusDist (π x) (π x'))
      S : ℝ) ≤ a * c / Real.exp κw ^ #X) (x : m) (z' : Fin 3 → ZMod R) :
    (a : ℝ)⁻¹ * ∑ x' ∈ univ.filter (fun x' ↦ torusCoarse a R (π x') = z'), ‖S x x'‖ ≤
      c * Real.exp (-(γw * ZMod.torusSupDist (torusCoarse a R (π x)) z') -
        κw * AbelianGauge.Polymer.size K X) := by
  have ha : (0 : ℝ) < a := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne a)
  have hκ : 0 ≤ κw := hγ0.trans hγκ
  have hmono : weightedRowNorm (expWeight (γw / a) fun x x' ↦
      LatticeGauge.torusDist (π x) (π x')) S ≤
      weightedRowNorm (expWeight (ϑ / a) fun x x' ↦ LatticeGauge.torusDist (π x) (π x')) S :=
    weightedRowNorm_mono (fun i j ↦ by
      rw [← NNReal.coe_le_coe, coe_expWeight, coe_expWeight, Real.exp_le_exp]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hγϑ ha.le)
        (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _)) fun _ _ ↦ le_rfl
  have h := sum_norm_le_of_weightedRowNorm_torusCoarse π hγ0 S
    ((NNReal.coe_le_coe.2 hmono).trans hS) x z'
  have hp := inv_exp_pow_card_le hX hκ
  set D : ℝ := ((ZMod.torusSupDist (torusCoarse a R (π x)) z' : ℕ) : ℝ)
  have hrw : a * c / Real.exp κw ^ #X = a * c * (Real.exp κw ^ #X)⁻¹ := div_eq_mul_inv _ _
  rw [hrw] at h
  have hac : 0 ≤ a * c := by positivity
  have h2 : Real.exp γw * Real.exp (-(γw * D)) * (a * c * (Real.exp κw ^ #X)⁻¹) ≤
      Real.exp γw * Real.exp (-(γw * D)) * (a * c * (Real.exp (-κw) *
        Real.exp (-(κw * AbelianGauge.Polymer.size K X)))) := by gcongr
  have h3 : Real.exp γw * Real.exp (-(γw * D)) * (a * c * (Real.exp (-κw) *
        Real.exp (-(κw * AbelianGauge.Polymer.size K X)))) ≤
      a * (c * Real.exp (-(γw * D) - κw * AbelianGauge.Polymer.size K X)) := by
    have e : Real.exp γw * Real.exp (-(γw * D)) * (a * c * (Real.exp (-κw) *
        Real.exp (-(κw * AbelianGauge.Polymer.size K X)))) =
        a * (c * Real.exp (-(γw * D) - κw * AbelianGauge.Polymer.size K X)) *
          Real.exp (γw - κw) := by
      rw [show γw - κw = γw + -κw by ring, Real.exp_add, show -(γw * D) -
        κw * AbelianGauge.Polymer.size K X = -(γw * D) + -(κw * AbelianGauge.Polymer.size K X)
        by ring, Real.exp_add]
      ring
    rw [e]
    have : Real.exp (γw - κw) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h0 : 0 ≤ a * (c * Real.exp (-(γw * D) - κw * AbelianGauge.Polymer.size K X)) := by
      positivity
    nlinarith
  rw [inv_mul_le_iff₀ ha]
  exact h.trans (h2.trans h3)

end ComponentNorm

section PrintedBound

open ZMod LatticeGauge LatticeGauge.Abelian Complex SimpleGraph
open scoped Kronecker

variable {s : Type*} [DecidableEq s] [Fintype s]
  (γ : Fin 3 → Matrix s s ℂ) (w : Fin 4 → ℝ) (ρ : ℝ)

/-- **Input of `exists_chargeCeiling_norm_localDeterminantC_le_printed`, hence of the corrected
finals**: the reduction of FBM1 Proposition 6.1 to the bound with the carrier's constant (bound and
analyticity only; periodic boundary; NOT the source statement; QED3.tex 31a47c5
`prop:local-determinant-expansion` l.8280–8288: `Ẽ_k(X, ·)`, `E^d_k(X, ·)` analytic on `G̃_k`
with `|Ẽ_k(X, A)|, |E^d_k(X, A)| ≤ C_d M³ e^{-(κ+1) d_M(X)}`), in FBM1's dimension three at
FBM1's objects and parameters. FBM1's polymer of a walk is the union of its cubes and their
one-layer neighbourhoods (l.7474–7476): the parameter cubes `X'_k = □_k^{~1}` (`cubeNeighbours`,
`K_c = 27`); `X ∈ 𝒫_k` is a face-connected set of `M`-cubes (l.7460–7461) and `d_M(X)` its size
`AbelianGauge.Polymer.size`. There are a constant `C` and a threshold constant `M₀`, both
independent of `κ`, such that for every `κ ≥ 0` there is a charge ceiling `ē₀ > 0` (FBM1's
order: `κ` before `M` and the ceiling, `prop:ordered-constants`, `eq:constants-M`) with: for every
`k₀`, `M = sc / L^{k₀} ≥ M₀ e^{27(κ+2)}` (FBM1's `M ≥ 108 π C_V a' e^{27 κ'}`, l.20909–20910),
`0 < e ≤ ē₀`, `A ∈ G̃_k` with bound `e^{-1+ε}` (as in
`exists_chargeCeiling_analyticAt_localDeterminantC`) and face-connected `X`, `Ẽ_{k₀}(X, ·)` and
`E^d_{k₀}(X, ·)` at `q = e` are analytic at `A` and bounded by `C_d M³ e^{-(κ+1) d_M(X)}` with
`C_d = 2^7 π b e (1 + |s|) |s| e^{27(κ+2)} C` (all spinor types `s`); the printed `C_d` is
`exists_chargeCeiling_norm_localDeterminantC_le_printed`. Here `C` is the walk constant of
`exists_analyticOnNhd_localDeterminantC_coarseTransportMap_of_gauge` (independent of `κ` and `M`)
and `e^{27(κ+2)}` is the parameter-cube weight `r^{K_c}`. Proof:
`exists_chargeCeiling_analyticAt_localDeterminantC` at `r = e^{κ+2}`, `K_c = 27`; the row count
`card_blockedRowSupport_cubeNeighbours_le`; `d_M(X) ≤ |X|_M - 1`
(`AbelianGauge.Polymer.size_le_card_sub_one`); `le_mul_pow_mul_exp_neg_of_card_rows_le`. The
constants are uniform in `b ∈ [b₀, b₁]` (quantified after them; smallness conditions at `b₁`). -/
theorem exists_chargeCeiling_norm_localDeterminantC_le_exp_size
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ ϑ : ℝ, 0 < ϑ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ (N' k₀ : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc → M₀ * Real.exp (27 * (κ + 2)) ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ A : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ,
      IsLocallyGaugeBounded (L ^ k₀) (L * N') (sc / L ^ k₀) ((5 * (sc / L ^ k₀) : ℕ) : ℝ)
        (e ^ (-1 + ε)) (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
      ∀ X : Finset (Fin 3 → ZMod K),
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
      ‖localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N'))
          L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀ torusLift (1 ⊗ₖ Γ)
          (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
          (fun k ↦ cubeNeighbours k) X A‖ ≤
        2 ^ 7 * Real.pi * b * Real.exp 1 * (1 + Fintype.card s) * Fintype.card s *
          Real.exp (27 * (κ + 2)) * C * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
          Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
      ‖symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
          torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) X B) A‖ ≤
        2 ^ 7 * Real.pi * b * Real.exp 1 * (1 + Fintype.card s) * Fintype.card s *
          Real.exp (27 * (κ + 2)) * C * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
          Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
      AnalyticAt ℂ (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
          torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) X B) A ∧
      AnalyticAt ℂ (symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ
          (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
          (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀ torusLift (1 ⊗ₖ Γ)
          (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) X B)) A ∧
      ∀ y : ℝ, (weightedRowNorm (expWeight (ϑ / (L ^ k₀ : ℕ))
          (fun x x' : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × s ↦
            torusDist x.1.1 x'.1.1))
          (blockedPropagatorAtC γ w ρ (torusCast (L ^ k₀ * (L * N')))
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
            torusLift (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
            (fun k ↦ cubeNeighbours k) X A y) : ℝ) ≤
        ((L ^ k₀ : ℕ) : ℝ) * (2 ^ 6 * Real.exp (27 * (κ + 2)) * C) / Real.exp (κ + 2) ^ #X := by
  obtain ⟨ϑ, hϑ, C, hC, M₀, H⟩ := exists_chargeCeiling_analyticAt_localDeterminantC (n := 2) γ w ρ
    (by norm_num) hγ hγγ hw hρ hw0 L hL hb₀ hb₀₁ hbL hε (s := s)
  refine ⟨ϑ, hϑ, C, hC, M₀, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H (Real.exp (κ + 2)) (Real.one_le_exp (by linarith)) 27
  refine ⟨ē₀, hē₀, fun b hb₀b hbb₁ N' k₀ _ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e
    he he₀ A hG X hX ↦ ?_⟩
  replace hM : M₀ * Real.exp (κ + 2) ^ 27 ≤ ((sc / L ^ k₀ : ℕ) : ℝ) := by
    rw [← Real.exp_nat_mul]
    exact le_of_eq_of_le (by norm_num) hM
  have hb : 0 < b := hb₀.trans_le hb₀b
  have hX' : ∀ k : Fin 3 → ZMod K, #(cubeNeighbours k) ≤ 27 := fun k ↦ by
    simpa using card_cubeNeighbours_le k
  have key := fun A' hA' ↦ H b hb₀b hbb₁ N' k₀ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM
    (Fin 3 → ZMod K) (fun k ↦ cubeNeighbours k) hX' e he he₀ A' hA' X
  have h₁ := key A hG
  have h₂ := key (-A) hG.neg
  have h₃ := key (star A) hG.star
  have h₄ := key (-star A) hG.star.neg
  have hrows := card_blockedRowSupport_cubeNeighbours_le (s := s) (n := 2) hNK X
  have hdvd' : L ^ k₀ ∣ sc := (dvd_mul_left (L ^ k₀) L).trans hdvd
  have hℓ0 : L ^ k₀ ≠ 0 := pow_ne_zero k₀ (NeZero.ne L)
  have hsz := AbelianGauge.Polymer.size_le_card_sub_one hX
  have hexp : Real.exp (κ + 2) ^ 27 = Real.exp (27 * (κ + 2)) := by
    rw [← Real.exp_nat_mul]
    norm_num
  refine ⟨h₁.1.trans ?_, (norm_fourTermMean_le h₁.1 h₂.1 h₃.1 h₄.1).trans ?_, h₁.2.1,
    analyticAt_symmetrizedTerm h₁.2.1 h₂.2.1 h₃.2.1 h₄.2.1,
    fun y ↦ (h₁.2.2 y).trans_eq (by rw [hexp]; ring)⟩ <;>
  · refine (le_mul_pow_mul_exp_neg_of_card_rows_le (n := 2) hκ hb.le hC (Nat.cast_nonneg _)
      (by positivity) hdvd' hℓ0 (by exact_mod_cast hrows) hsz).trans_eq ?_
    rw [hexp]
    ring

/-- **The arithmetic of FBM1's printed `C_d`** (QED3.tex 31a47c5 l.8275–8277, `c_X = 54`): for
four spinor components and `C_w = 2^6 P`, the carrier constant `2^7 π b e (1 + 4) 4 P` is at most
`16 c_X C_w max{π/2 b e (1 + 2e), 2 + 58 e + b e}`. -/
theorem le_printed_localDeterminantConstant {b P Y : ℝ} (hb : 0 ≤ b) (hP : 0 ≤ P) (hY : 0 ≤ Y) :
    2 ^ 7 * Real.pi * b * Real.exp 1 * (1 + 4) * 4 * P * Y ≤
      16 * 54 * (2 ^ 6 * P) * max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
        (2 + 58 * Real.exp 1 + b * Real.exp 1) * Y := by
  have hx : 0 ≤ Real.pi * b * Real.exp 1 := by positivity
  have hxe : 0 ≤ Real.pi * b * Real.exp 1 * Real.exp 1 := by positivity
  have h1 : 40 * (Real.pi * b * Real.exp 1) ≤
      864 * (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1)) := by
    nlinarith
  have h40 := h1.trans (mul_le_mul_of_nonneg_left (le_max_left
    (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1)) (2 + 58 * Real.exp 1 + b * Real.exp 1))
    (by norm_num : (0 : ℝ) ≤ 864))
  generalize max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
    (2 + 58 * Real.exp 1 + b * Real.exp 1) = m at h40 ⊢
  have hPY : 0 ≤ 2 ^ 6 * P * Y := by positivity
  calc _ = 2 ^ 6 * P * Y * (40 * (Real.pi * b * Real.exp 1)) := by ring
    _ ≤ 2 ^ 6 * P * Y * (864 * m) := mul_le_mul_of_nonneg_left h40 hPY
    _ = _ := by ring

/-- **The carrier factor is at most FBM1's calibrated `C_w`** (QED3.tex 31a47c5
eq:rgcov-top-constants l.12901–12905, again l.21001–21003: `α₀ = 1/54`,
`C^P = 116 C_P^ph M^{402 α₀}`, `C_w^{(1)} = max{C^F, C^P, 4 e^{2γ_w} M^{27 α₀}}`,
`C_w = 64 K_pol C_w^{(1)}`, `K_pol = 72^54/36` l.8843): if `M ≥ (e^{27(κ+2)} C)²`, the carrier
factor `2^6 e^{27(κ+2)} C` is at most `C_w`, for every `C^F`, `C_P^ph` and `γ_w ≥ 0`, through
the term `4 e^{2γ_w} M^{27 α₀} = 4 e^{2γ_w} M^{1/2}` alone. -/
theorem le_calibrated_walkConstant {κ C M CF CPph γw : ℝ} (hC : 0 ≤ C) (hγw : 0 ≤ γw)
    (hM : (Real.exp (27 * (κ + 2)) * C) ^ 2 ≤ M) :
    2 ^ 6 * Real.exp (27 * (κ + 2)) * C ≤
      64 * (72 ^ 54 / 36) * max CF (max (116 * CPph * M ^ (402 * (1 / 54 : ℝ)))
        (4 * Real.exp (2 * γw) * M ^ (27 * (1 / 54 : ℝ)))) := by
  have hX0 : 0 ≤ Real.exp (27 * (κ + 2)) * C := by positivity
  have hM0 : 0 ≤ M := (sq_nonneg _).trans hM
  have hr : 0 ≤ M ^ (27 * (1 / 54 : ℝ)) := Real.rpow_nonneg hM0 _
  have hsq : Real.exp (27 * (κ + 2)) * C ≤ M ^ (27 * (1 / 54 : ℝ)) := by
    rw [show (27 : ℝ) * (1 / 54) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
    calc Real.exp (27 * (κ + 2)) * C = Real.sqrt ((Real.exp (27 * (κ + 2)) * C) ^ 2) :=
          (Real.sqrt_sq hX0).symm
      _ ≤ Real.sqrt M := Real.sqrt_le_sqrt hM
  have hK : (1 : ℝ) ≤ 72 ^ 54 / 36 := by norm_num
  have he : (1 : ℝ) ≤ Real.exp (2 * γw) := Real.one_le_exp (by positivity)
  have h4 : Real.exp (27 * (κ + 2)) * C ≤ 4 * Real.exp (2 * γw) * M ^ (27 * (1 / 54 : ℝ)) := by
    nlinarith [mul_nonneg (sub_nonneg.2 he) hr]
  have h40 : 0 ≤ 4 * Real.exp (2 * γw) * M ^ (27 * (1 / 54 : ℝ)) := hX0.trans h4
  calc 2 ^ 6 * Real.exp (27 * (κ + 2)) * C = 64 * (Real.exp (27 * (κ + 2)) * C) := by ring
    _ ≤ 64 * (72 ^ 54 / 36) * (4 * Real.exp (2 * γw) * M ^ (27 * (1 / 54 : ℝ))) := by
        nlinarith [mul_nonneg (sub_nonneg.2 hK) h40]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (le_max_right _ _))
        (by norm_num)

/-- **The printed `C_d` at the coefficient `b ∈ [0, 1]` and the carrier factor is at most FBM1's
`C_d` at `b = 1` with the calibrated `C_w`** (QED3.tex 31a47c5 l.8274–8277 with `b = 1`
l.6893, `C_w` of eq:rgcov-top-constants l.12901–12905): `le_calibrated_walkConstant` and the
monotonicity of `max{π/2 b e (1 + 2e), 2 + 58 e + b e}` in `b`. -/
theorem printed_le_calibrated_localDeterminantConstant {κ C M CF CPph γw b : ℝ} (hC : 0 ≤ C)
    (hγw : 0 ≤ γw) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hM : (Real.exp (27 * (κ + 2)) * C) ^ 2 ≤ M) :
    16 * 54 * (2 ^ 6 * Real.exp (27 * (κ + 2)) * C) *
        max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
          (2 + 58 * Real.exp 1 + b * Real.exp 1) ≤
      16 * 54 * (64 * (72 ^ 54 / 36) * max CF (max (116 * CPph * M ^ (402 * (1 / 54 : ℝ)))
          (4 * Real.exp (2 * γw) * M ^ (27 * (1 / 54 : ℝ))))) *
        max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
          (2 + 58 * Real.exp 1 + Real.exp 1) := by
  have hT : 0 ≤ Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1) := by positivity
  have hmx : max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
      (2 + 58 * Real.exp 1 + b * Real.exp 1) ≤
        max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1)) (2 + 58 * Real.exp 1 + Real.exp 1) :=
    max_le_max (by nlinarith [mul_le_mul_of_nonneg_left hb1 hT])
      (by nlinarith [mul_le_mul_of_nonneg_right hb1 (Real.exp_pos 1).le])
  have hmx0 : 0 ≤ max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
      (2 + 58 * Real.exp 1 + b * Real.exp 1) := le_max_of_le_left (by positivity)
  have hw := le_calibrated_walkConstant (CF := CF) (CPph := CPph) hC hγw hM
  have hw0 : 0 ≤ 2 ^ 6 * Real.exp (27 * (κ + 2)) * C := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left hw (by norm_num)) hmx hmx0
    (mul_nonneg (by norm_num) (hw0.trans hw))

/-- **Input of `exists_chargeCeiling_norm_symmetrizedTerm_add_sub_le` and
`exists_chargeCeiling_norm_localDeterminant_le_printed_forall_level`, hence of the corrected
finals**: the reduction of FBM1 Proposition 6.1 (carrier `C_w`, periodic boundary) — NOT the source
statement: the bound in the printed-numeral form and the `C_w` witness (QED3.tex
31a47c5 `prop:local-determinant-expansion` l.8280–8288, `C_d` l.8274–8277 and again
l.21016–21017, the `C_w` bounds l.8241–8253): for FBM1's four-component spinors (`|s| = 4`),
under the hypotheses of `exists_chargeCeiling_norm_localDeterminantC_le_exp_size`, for every rate
`κ_w ≥ κ + 2` (FBM1's `κ_w = κ + κ₀ + 3` with `κ₀ > 0`, l.8242, is a case) and
`C_w = 2^6 e^{27 κ_w} C`, the polymer-propagator factor `2^(n+4) r^{K_c} C` of
`exists_localDeterminant_blockedPropagatorC` at `n = 2`, `r = e^{κ_w}`, `K_c = 27` (`C` the walk
constant, independent of `κ`, `κ_w` and `M`):

* `Ẽ_{k₀}(X, ·)` and `E^d_{k₀}(X, ·)` are analytic at `A` and
  `|Ẽ_{k₀}(X, A)|, |E^d_{k₀}(X, A)| ≤ C_d M³ e^{-(κ+1) d_M(X)}` with the printed
  `C_d = 16 c_X C_w max{π/2 b e (1 + 2e), 2 + 58 e + b e}`, `c_X = 54`;
* the same `C_w` witnesses FBM1's component sup-norm bound (l.8246–8248): for `0 ≤ γ_w ≤ γd`,
  every `y`, every row `x` and every unit block `Δ_{z'}` of the carrier's means
  (`torusCoarse ℓ₁ (L N')`, `ℓ₁ = L^{k₀}`),
  `ℓ₁⁻¹ ∑_{x' ∈ Δ_{z'}} |S_y(X, A)(x, x')| ≤ C_w e^{-γ_w d(z, z') - κ_w d_M(X)}`, `z` the block
  of `x`, `d` the sup distance of the blocks, `S_y(X, A)` the propagator inserted in `Ẽ`
  (`blockedPropagatorAtC`; the factor `ℓ₁⁻¹` is the one `Ẽ` carries, `ℓ₁⁻¹ b²` for FBM1's `b_k²`)
  and `γd = min(ϑ, 2)` (FBM1's `γ`) for the rate `ϑ` of the carrier's weighted row norm
  (`inv_mul_sum_norm_le_of_weightedRowNorm_le`; `γ_w ≤ 2 ≤ κ_w` absorbs the block diameter).

The carrier's propagators come from its walk expansion, not FBM1's cover construction, so the
value of `C_w` is the carrier's; the comparison with FBM1's calibrated `C_w = 64 K_pol C_w^{(1)}`
(eq:rgcov-top-constants l.12901–12905) at `κ_w = κ + 2` is
`printed_le_calibrated_localDeterminantConstant` (for `M ≥ (e^{27(κ+2)} C)²`). Proof:
`exists_chargeCeiling_norm_localDeterminantC_le_exp_size` at `κ_w - 2` and
`le_printed_localDeterminantConstant`. The constants are uniform in `b ∈ [b₀, b₁]` (quantified
after them; smallness conditions at `b₁`). -/
theorem exists_chargeCeiling_norm_localDeterminantC_le_printed (hs : Fintype.card s = 4)
    (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0)
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (hρ : 0 < ρ) (hw0 : ∀ i, 0 < w i)
    (L : ℕ) [NeZero L] (hL : Odd L) {b₀ b₁ bL : ℝ} (hb₀ : 0 < b₀) (hb₀₁ : b₀ ≤ b₁) (hbL : 0 < bL)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ M₀ : ℝ, ∀ κ : ℝ, 0 ≤ κ → ∀ κw : ℝ, κ + 2 ≤ κw →
      ∃ ē₀ : ℝ, 0 < ē₀ ∧
      ∀ b : ℝ, b₀ ≤ b → b ≤ b₁ →
      ∀ (N' k₀ : ℕ) [NeZero N'] (Γ : Matrix s s ℂ), Γ.IsHermitian → Γ * Γ = 1 →
      ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
      ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
      Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
      4 * (L * L ^ k₀) < sc → M₀ * Real.exp (27 * κw) ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
      ∀ e : ℝ, 0 < e → e ≤ ē₀ →
      ∀ A : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ,
      IsLocallyGaugeBounded (L ^ k₀) (L * N') (sc / L ^ k₀) ((5 * (sc / L ^ k₀) : ℕ) : ℝ)
        (e ^ (-1 + ε)) (fun l ↦ A (LatticeLink.equivCubicalCell l)) →
      ∀ X : Finset (Fin 3 → ZMod K),
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
      ‖localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N'))
          L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀ torusLift (1 ⊗ₖ Γ)
          (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
          (fun k ↦ cubeNeighbours k) X A‖ ≤
        16 * 54 * (2 ^ 6 * Real.exp (27 * κw) * C) *
          max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
          Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
      ‖symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
          torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) X B) A‖ ≤
        16 * 54 * (2 ^ 6 * Real.exp (27 * κw) * C) *
          max (Real.pi / 2 * b * Real.exp 1 * (1 + 2 * Real.exp 1))
            (2 + 58 * Real.exp 1 + b * Real.exp 1) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
          Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) ∧
      AnalyticAt ℂ (fun B ↦ localDeterminantC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
          torusLift (1 ⊗ₖ Γ) (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) X B) A ∧
      AnalyticAt ℂ (symmetrizedTerm (fun B ↦ localDeterminantC γ w ρ
          (torusCast (L ^ k₀ * (L * N'))) (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀)
          (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀ torusLift (1 ⊗ₖ Γ)
          (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) B))
          (fun k ↦ cubeNeighbours k) X B)) A ∧
      ∀ γw : ℝ, 0 ≤ γw → γw ≤ γd → ∀ (y : ℝ)
        (x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × s)
        (z' : Fin 3 → ZMod (L * N')),
        ((L ^ k₀ : ℕ) : ℝ)⁻¹ * ∑ x' ∈ univ.filter
            (fun x' : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × s ↦
              torusCoarse (L ^ k₀) (L * N') x'.1.1 = z'),
          ‖blockedPropagatorAtC γ w ρ (torusCast (L ^ k₀ * (L * N')))
            (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
            torusLift (blockMeanUnits (torusCoarse L N') (expPhaseC e
              (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
            (fun k ↦ cubeNeighbours k) X A y x x'‖ ≤
        2 ^ 6 * Real.exp (27 * κw) * C *
          Real.exp (-(γw * ZMod.torusSupDist (torusCoarse (L ^ k₀) (L * N') x.1.1) z') -
            κw * AbelianGauge.Polymer.size K X) := by
  obtain ⟨ϑ, hϑ, C, hC, M₀, H⟩ := exists_chargeCeiling_norm_localDeterminantC_le_exp_size γ w ρ hγ
    hγγ hw hρ hw0 L hL hb₀ hb₀₁ hbL hε
  refine ⟨min ϑ 2, lt_min hϑ two_pos, C, hC, M₀, fun κ hκ κw hκw ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H (κw - 2) (by linarith only [hκ, hκw])
  refine ⟨ē₀, hē₀, fun b hb₀b hbb₁ N' k₀ _ Γ hΓ hΓΓ m hm0 hm1 sc K _ hNK hdvd hodd hN3 hsc hM e
    he he₀ A
    hG X hX ↦ ?_⟩
  have hb : 0 < b := hb₀.trans_le hb₀b
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ :=
    H b hb₀b hbb₁ N' k₀ Γ hΓ hΓΓ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc (by rwa [sub_add_cancel]) e
      he he₀ A hG X hX
  simp only [sub_add_cancel] at h₁ h₂ h₅
  have hP : 0 ≤ Real.exp (27 * κw) * C := by positivity
  have hY : 0 ≤ ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
      Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) := by positivity
  have hsz := AbelianGauge.Polymer.size_nonneg (N := K) X
  have hYY : ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
      Real.exp (-((κw - 2 + 1) * AbelianGauge.Polymer.size K X)) ≤
      ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 * Real.exp (-((κ + 1) * AbelianGauge.Polymer.size K X)) := by
    have h := mul_le_mul_of_nonneg_right (show κ + 1 ≤ κw - 2 + 1 by linarith only [hκw]) hsz
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg h)) (by positivity)
  have key := le_printed_localDeterminantConstant hb.le hP hY
  have hK : 0 ≤ 2 ^ 7 * Real.pi * b * Real.exp 1 * (1 + 4) * 4 * (Real.exp (27 * κw) * C) := by
    positivity
  have hmono := mul_le_mul_of_nonneg_left hYY hK
  have hs' : (Fintype.card s : ℝ) = 4 := by exact_mod_cast hs
  have hc : 0 ≤ 2 ^ 6 * Real.exp (27 * κw) * C := by positivity
  have h2κ : (2 : ℝ) ≤ κw := by linarith only [hκ, hκw]
  have hW : ∀ γw : ℝ, 0 ≤ γw → γw ≤ min ϑ 2 → ∀ (y : ℝ)
      (x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × s)
      (z' : Fin 3 → ZMod (L * N')),
      ((L ^ k₀ : ℕ) : ℝ)⁻¹ * ∑ x' ∈ univ.filter
          (fun x' : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × s ↦
            torusCoarse (L ^ k₀) (L * N') x'.1.1 = z'),
        ‖blockedPropagatorAtC γ w ρ (torusCast (L ^ k₀ * (L * N')))
          (torusCoarse (L ^ k₀) (L * N')) L (L ^ k₀) (m + ρ / 2 * ∑ i, w i) sc Γ b bL e k₀
          torusLift (blockMeanUnits (torusCoarse L N') (expPhaseC e
            (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N')) A))
          (fun k ↦ cubeNeighbours k) X A y x x'‖ ≤
      2 ^ 6 * Real.exp (27 * κw) * C *
        Real.exp (-(γw * ZMod.torusSupDist (torusCoarse (L ^ k₀) (L * N') x.1.1) z') -
          κw * AbelianGauge.Polymer.size K X) := fun γw hγ0 hγ y x z' ↦ by
    have h := inv_mul_sum_norm_le_of_weightedRowNorm_le (a := L ^ k₀) (R := L * N')
      (fun x : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × s ↦ x.1.1) hγ0
      (hγ.trans (min_le_left _ _)) ((hγ.trans (min_le_right _ _)).trans h2κ) hc _ hX (h₅ y) x z'
    exact h
  refine ⟨h₁.trans (Eq.trans_le ?_ (hmono.trans (key.trans_eq ?_))),
    h₂.trans (Eq.trans_le ?_ (hmono.trans (key.trans_eq ?_))), h₃, h₄, hW⟩ <;>
    (try rw [hs']) <;> ring

end PrintedBound

end AffineSignedPerm
