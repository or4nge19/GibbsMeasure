/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLieMeanAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataContinuity
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound
public import GibbsMeasure.Model.LatticeGauge.AveragePlaquette

/-!
# CMP 98 Proposition 2 for every member of `IsBlockAverage`: the iteration, uniform in the depth

T. Bałaban, *Averaging operations for lattice gauge theories*, CMP 98 (1985), 17, §B, p. 26: if the
plaquettes of the fine field `U` are within `α₀ η²` of `1`, `η = L^{-k}` ((52)), then by
Proposition 1 applied `k` times the plaquettes of the `j`-fold average are within
`α₀ L^{2j} η² + C₀ (α₀ L^{2j} η²)² [1 + L^{-2} (1 + C₀ α₀)² + …]` of `1` ((53)), and for
`α₀ ≤ c₂ = min {1/(3 C₀), c₂'/2}` the `k`-fold average has `|Ū^k(∂p) - 1| < α₀ + 2 C₀ α₀² < 2 α₀`
((54), Proposition 2); "it is enough to assume (52) for `p ⊂ B^k(x) ∪ B^k(y) ∪ B^k(z) ∪ B^k(w)`".
Here for every member `𝓐` of `IsBlockAverage` (a variable), every dimension and every `n`, along
the tower `A = fun j ↦ 𝓐 (towerSize L N j)`, with the constants chosen before the depth, the base
torus, the field and `α₀`.

* `IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le_sq`: (51) in the printed normalisation
  `L² ϖ + C₀ (L² ϖ)²` (the constant of `exists_norm_plaquetteHolonomy_sub_one_le` divided by `L⁴`).
* `norm_plaquetteHolonomy_finestAverage_sub_one_le_iterate`: the induction of (53) for ANY one-step
  maps `A` whose steps satisfy (51) with constants `C`, `ϖ₀` (a lemma about a variable family; for a
  member its premise is the theorem above): on the cone `B^{K-i₀}` of a plaquette `p₀` of level
  `i₀`, the average on level `i` is within the `(K - i)`-th iterate of `x ↦ L² x + C (L² x)²`.
* `IsBlockAverage.exists_norm_plaquetteHolonomy_finestAverage_sub_one_le`: **(53) for a member, at
  every level**: if `L ≥ 2`, the level `i₀` has side `≥ M₀` and `≥ 3` (then every level does:
  RV90 F6), `C₀ α₀ ≤ 1/3`, `2 α₀ ≤ ϖ₀` (the printed `α₀ ≤ c₂`, written without division) and the
  finest plaquettes of the cone of `p₀` are within `α₀ / L^{2(K - i₀)}`, then every plaquette of
  level `i` in the cone is within `a_i + 2 C₀ a_i²`, `a_i = α₀ / L^{2(i - i₀)}`.
* `IsBlockAverage.exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_two_mul`: **(54),
  Proposition 2 for a member**: at `p₀`, within `α₀ + 2 C₀ α₀² ≤ 2 α₀`.
* Witnesses: `IsBlockAverage.exists_norm_plaquetteHolonomy_finestAverage_specialUnitaryField_
  sub_one_le` (every small finest field `exp (i Z₀)` satisfies (52) with `α₀ = 4 θ L^{2(K - i₀)}`),
  and the instances at the double-contour average (0.4) of CMP 109 (`M₀ = 1`) and at the Lie-mean
  `𝓜` (`M₀ = 3`, every threshold of `IsLieMeanThreshold`).

* `exists_norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le_of_threshold`: (51) at
  `𝓜` at every threshold `IsLieMeanThreshold ι n L ω` (every rank, every dimension; the YM4 case
  `d = 4` included), one line from the class theorem and membership.

**The depth.** (51) here is CMP 98 Proposition 1 TRANSFERRED to every member (the printed average
(42) is corner-covariant and not a member). The induction uses it only through the printed leading
constant `L²` (`a_{j+1} = L² a_j`, so `a_K = α₀` for every depth) and through `C₀`, `ϖ₀` chosen
before the torus; both are proved for every member with no quantitative field of the class. The
print's `C₀` depends on `d` only; here it depends on `d`, `n`, `L` and the member.

**The guard.** Every step is onto a torus of side `≥ max M₀ 3` (the level `i₀` and all finer
levels). For the Lie-mean `𝓜` (`M₀ = 3`) on a tower of base side `2` (YM4's `towerSize L 2`), the
step onto the level `0` (side `2`) is outside: the coarsest admissible level is `1`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

open LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  [NeZero L]

/-- **CMP 98 Proposition 1 (51) transferred to a member, in the printed normalisation**
(`IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le` with its constant divided by `L⁴`;
the printed leading constant `L²`): there are `C₀ ≥ 0`
and `ϖ₀ > 0`, chosen before the torus, the plaquette and the field, such that on every coarse torus
of side `N ≥ M₀`, `N ≥ 3`, if every fine plaquette with corners over the four blocks of `p'`
(`Δ(p')`, (46)) is within `ϖ ≤ ϖ₀` of `1` ((44)), then `|∂(𝓐 W)(p') - 1| ≤ L² ϖ + C₀ (L² ϖ)²`. -/
theorem IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le_sq
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N], M₀ ≤ N → 3 ≤ N →
      ∀ (p' : LatticePlaquette (ι → ZMod N) ι)
        (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) (ϖ : ℝ),
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x ∈ p'.corners (Pi.single · 1)) →
            ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ ϖ) → ϖ ≤ ϖ₀ →
        ‖((plaquetteHolonomy (Pi.single · 1) (𝓐 N W) p' : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * ϖ + C₀ * ((L : ℝ) ^ 2 * ϖ) ^ 2 := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ := h𝓐.exists_norm_plaquetteHolonomy_sub_one_le
  have hL0 : (L : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne L
  have hL4 : (0 : ℝ) < (L : ℝ) ^ 4 := by positivity
  refine ⟨C₀ / (L : ℝ) ^ 4, ϖ₀, div_nonneg hC₀ hL4.le, hϖ₀,
    fun N _ hM hN p' W ϖ hW hϖ ↦ (h N hM hN p' W ϖ hW hϖ).trans (le_of_eq ?_)⟩
  have e : C₀ / (L : ℝ) ^ 4 * ((L : ℝ) ^ 2 * ϖ) ^ 2 = C₀ * ϖ ^ 2 := by
    rw [div_mul_eq_mul_div, div_eq_iff (pow_ne_zero 4 hL0)]
    ring
  rw [e]

/-- **The tower induction of CMP 98 (53), for any one-step maps** (a lemma about a variable
family `A`; for a member of `IsBlockAverage` its premise `hA` is
`IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le_sq`): if every step `A j`, `i₀ ≤ j < K`,
satisfies (51) with the constants `C`, `ϖ₀` (on the four blocks `Δ(p')`), the finest plaquettes
of the cone of `p₀` (corners over the corners of `p₀`, Bałaban's `B^{K-i₀}`) are within `a` of
`1`, and the iterates of `f x = L² x + C (L² x)²` before the last one stay below `ϖ₀`, then every
plaquette of level `i` in the cone of `p₀` has the average within `f^[K - i] a` of `1`. -/
theorem norm_plaquetteHolonomy_finestAverage_sub_one_le_iterate {N K i₀ : ℕ} [NeZero N]
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j) {C ϖ₀ : ℝ}
    (hA : ∀ j, i₀ ≤ j → j < K → ∀ (p' : LatticePlaquette (ι → ZMod (towerSize L N j)) ι)
      (W : LevelField ι n L N (j + 1)) (ϖ : ℝ),
      (∀ p : LatticePlaquette (ι → ZMod (towerSize L N (j + 1))) ι,
        (∀ x ∈ p.corners (Pi.single · 1),
          torusBlockIndex L (towerSize L N j) x ∈ p'.corners (Pi.single · 1)) →
          ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ ϖ) → ϖ ≤ ϖ₀ →
      ‖((plaquetteHolonomy (Pi.single · 1) (A j W) p' : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * ϖ + C * ((L : ℝ) ^ 2 * ϖ) ^ 2)
    (U : LevelField ι n L N K) (a : ℝ)
    (hsmall : ∀ t, t < K - i₀ →
      (fun x ↦ (L : ℝ) ^ 2 * x + C * ((L : ℝ) ^ 2 * x) ^ 2)^[t] a ≤ ϖ₀)
    (p₀ : LatticePlaquette (ι → ZMod (towerSize L N i₀)) ι)
    (hU : ∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      (∀ x ∈ q.corners (Pi.single · 1), towerIndex L N K i₀ x ∈ p₀.corners (Pi.single · 1)) →
        ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ ≤ a)
    {i : ℕ} (hi₀ : i₀ ≤ i) (hiK : i ≤ K) (p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι)
    (hp : ∀ x ∈ p.corners (Pi.single · 1), towerIndex L N i i₀ x ∈ p₀.corners (Pi.single · 1)) :
    ‖((plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N i U b A) p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
      (fun x ↦ (L : ℝ) ^ 2 * x + C * ((L : ℝ) ^ 2 * x) ^ 2)^[K - i] a := by
  suffices key : ∀ j (hj : j ≤ K), i₀ ≤ j →
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N j)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N j i₀ x ∈ p₀.corners (Pi.single · 1)) →
        ‖((plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N j U b A) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          (fun x ↦ (L : ℝ) ^ 2 * x + C * ((L : ℝ) ^ 2 * x) ^ 2)^[K - j] a from
    key i hiK hi₀ p hp
  intro j hj
  induction hj using Nat.decreasingInduction with
  | self =>
    intro _ p hp
    have e : (fun b ↦ finestAverage L N K U b A) = U :=
      funext fun b ↦ finestAverage_self_apply_of_map U b A
    rw [e, Nat.sub_self, Function.iterate_zero_apply]
    exact hU p hp
  | of_succ j hjK ih =>
    intro hij p hp
    rw [finestAverage_succ (by omega) U A]
    have hK : K - j = K - (j + 1) + 1 := by omega
    rw [hK, Function.iterate_succ_apply']
    refine hA j hij hjK p _ _ (fun q hq ↦ ih (by omega) q fun x hx ↦ ?_) (hsmall _ (by omega))
    rw [towerIndex_succ_eq_towerIndex_torusBlockIndex hij]
    exact hp _ (hq x hx)

/-- The levels of a tower above a level of side at least `M` have side at least `M`. -/
theorem le_towerSize_of_le {N : ℕ} {M i₀ j : ℕ} (hM : M ≤ towerSize L N i₀) (hj : i₀ ≤ j) :
    M ≤ towerSize L N j := by
  refine hM.trans ?_
  rw [towerSize_eq, towerSize_eq]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (NeZero.pos L) hj)

/-- The printed smallness `C₀ α₀ ≤ 1/3`, `2 α₀ ≤ ϖ₀` keeps `x + 2 C₀ x²` below `ϖ₀` for
`0 ≤ x ≤ α₀`. -/
theorem add_two_mul_mul_sq_le_of_le {C₀ α₀ ϖ₀ x : ℝ} (hC₀ : 0 ≤ C₀) (hCα : C₀ * α₀ ≤ 1 / 3)
    (hϖ : 2 * α₀ ≤ ϖ₀) (hx0 : 0 ≤ x) (hx : x ≤ α₀) : x + 2 * C₀ * x ^ 2 ≤ ϖ₀ := by
  have h1 : C₀ * x ≤ 1 / 3 := (mul_le_mul_of_nonneg_left hx hC₀).trans hCα
  have h2 : 2 * C₀ * x ^ 2 = 2 * (C₀ * x) * x := by ring
  have h3 : 2 * (C₀ * x) * x ≤ 2 * (1 / 3) * x :=
    mul_le_mul_of_nonneg_right (by linarith) hx0
  linarith

/-- `ℓ^{2t} (α₀ / ℓ^{2s}) ≤ α₀` for `t ≤ s`, `ℓ ≥ 1`, `α₀ ≥ 0`. -/
theorem pow_mul_div_pow_le {ℓ α₀ : ℝ} (hL : 1 ≤ ℓ) (hα₀ : 0 ≤ α₀) {t s : ℕ} (hts : t ≤ s) :
    ℓ ^ (2 * t) * (α₀ / ℓ ^ (2 * s)) ≤ α₀ := by
  have hP : 0 < ℓ ^ (2 * s) := pow_pos (by linarith) _
  rw [mul_div_assoc', div_le_iff₀ hP, mul_comm α₀]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL (by omega)) hα₀

/-- `ℓ^{2(K - i)} (α₀ / ℓ^{2(K - i₀)}) = α₀ / ℓ^{2(i - i₀)}` for `i₀ ≤ i ≤ K`, `ℓ ≠ 0`. -/
theorem pow_mul_div_pow_eq {ℓ α₀ : ℝ} (hL : ℓ ≠ 0) {K i i₀ : ℕ} (hi₀ : i₀ ≤ i) (hiK : i ≤ K) :
    ℓ ^ (2 * (K - i)) * (α₀ / ℓ ^ (2 * (K - i₀))) = α₀ / ℓ ^ (2 * (i - i₀)) := by
  have h2 : 2 * (K - i₀) = 2 * (K - i) + 2 * (i - i₀) := by omega
  rw [h2, pow_add, mul_div_assoc', mul_div_mul_left _ _ (pow_ne_zero _ hL)]

/-- **CMP 98 (53) for every member of `IsBlockAverage`, at every level, uniformly in the depth**
(T. Bałaban, CMP 98 (1985), 17, p. 26, with the locality remark after (54)): there are `C₀ ≥ 0`
and `ϖ₀ > 0` such that for every base torus `N`, finest level `K`, coarsest level `i₀ ≤ K` of side
`≥ M₀` and `≥ 3`, finest field `U` and `α₀ ≥ 0` with `C₀ α₀ ≤ 1/3` and `2 α₀ ≤ ϖ₀` (the printed
`α₀ ≤ c₂ = min {1/(3 C₀), c₂'/2}`), if every finest plaquette with corners over the corners of the
plaquette `p₀` of level `i₀` (`B^{K-i₀}`) is within `α₀ / L^{2(K - i₀)}` of `1` ((52),
`η = L^{-(K-i₀)}`), then every plaquette `p` of level `i ∈ [i₀, K]` in that cone has the average
`Ū^{K-i}` within `a + 2 C₀ a²` of `1`, `a = α₀ / L^{2(i - i₀)}` ((53), the geometric series
bounded by `2`). The constants are those of (51) in the printed normalisation. -/
theorem IsBlockAverage.exists_norm_plaquetteHolonomy_finestAverage_sub_one_le (hL : 2 ≤ L)
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K i₀ : ℕ), i₀ ≤ K →
      M₀ ≤ towerSize L N i₀ → 3 ≤ towerSize L N i₀ →
      ∀ (U : LevelField ι n L N K) (α₀ : ℝ), 0 ≤ α₀ → C₀ * α₀ ≤ 1 / 3 → 2 * α₀ ≤ ϖ₀ →
      ∀ p₀ : LatticePlaquette (ι → ZMod (towerSize L N i₀)) ι,
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∀ x ∈ q.corners (Pi.single · 1), towerIndex L N K i₀ x ∈ p₀.corners (Pi.single · 1)) →
          ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * (K - i₀))) →
      ∀ i, i₀ ≤ i → i ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N i)) ι,
        (∀ x ∈ p.corners (Pi.single · 1), towerIndex L N i i₀ x ∈ p₀.corners (Pi.single · 1)) →
        ‖((plaquetteHolonomy (Pi.single · 1)
            (fun b ↦ finestAverage L N i U b fun j (V : LevelField ι n L N (j + 1)) ↦
              𝓐 (towerSize L N j) V) p :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
          α₀ / (L : ℝ) ^ (2 * (i - i₀)) + 2 * C₀ * (α₀ / (L : ℝ) ^ (2 * (i - i₀))) ^ 2 := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h51⟩ := h𝓐.exists_norm_plaquetteHolonomy_sub_one_le_sq
  refine ⟨C₀, ϖ₀, hC₀, hϖ₀,
    fun N _ K i₀ _ hM hN3 U α₀ hα₀ hCα hϖ p₀ hU i hi₀ hiK p hp ↦ ?_⟩
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hL2 : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (L : ℝ) ≠ 0 := by positivity
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = α₀ / (L : ℝ) ^ (2 * (K - i₀)) := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hak (t : ℕ) (ht : t ≤ K - i₀) : (L : ℝ) ^ (2 * t) * a ≤ α₀ := by
    rw [ha]
    exact pow_mul_div_pow_le hL1 hα₀ ht
  have hit (t : ℕ) (ht : t ≤ K - i₀) :=
    iterate_sq_add_le hL2 hC₀ hCα ha0 t (hak t ht)
  have key := norm_plaquetteHolonomy_finestAverage_sub_one_le_iterate
    (fun j (V : LevelField ι n L N (j + 1)) ↦ 𝓐 (towerSize L N j) V) (C := C₀) (ϖ₀ := ϖ₀)
    (fun j hj _ p' W ϖ hW hϖ' ↦ h51 (towerSize L N j) (le_towerSize_of_le hM hj)
      (le_towerSize_of_le hN3 hj) p' W ϖ hW hϖ') U a
    (fun t ht ↦ (hit t ht.le).trans (add_two_mul_mul_sq_le_of_le hC₀ hCα hϖ (by positivity)
      (hak t ht.le))) p₀ (fun q hq ↦ (hU q hq).trans_eq ha.symm) hi₀ hiK p hp
  refine key.trans ((hit (K - i) (by omega)).trans_eq ?_)
  rw [ha, pow_mul_div_pow_eq hL0 hi₀ hiK]

/-- **CMP 98 Proposition 2 (54) for every member of `IsBlockAverage`** (T. Bałaban, CMP 98 (1985),
17, p. 26, with the locality remark after (54)): with the constants of (51) in the printed
normalisation, chosen before the depth `K - i₀`, the base torus and the field: if `L ≥ 2`, the
coarsest level `i₀` has side `≥ M₀` and `≥ 3`, `C₀ α₀ ≤ 1/3`, `2 α₀ ≤ ϖ₀` and every finest
plaquette over the corners of `p₀` (`B^{K-i₀}`) is within `α₀ η²` of `1`, `η = L^{-(K-i₀)}`
((52)), then `|Ū^{K-i₀}(∂p₀) - 1| ≤ α₀ + 2 C₀ α₀² ≤ 2 α₀`. -/
theorem IsBlockAverage.exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_two_mul
    (hL : 2 ≤ L)
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K i₀ : ℕ), i₀ ≤ K →
      M₀ ≤ towerSize L N i₀ → 3 ≤ towerSize L N i₀ →
      ∀ (U : LevelField ι n L N K) (α₀ : ℝ), 0 ≤ α₀ → C₀ * α₀ ≤ 1 / 3 → 2 * α₀ ≤ ϖ₀ →
      ∀ p₀ : LatticePlaquette (ι → ZMod (towerSize L N i₀)) ι,
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∀ x ∈ q.corners (Pi.single · 1), towerIndex L N K i₀ x ∈ p₀.corners (Pi.single · 1)) →
          ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * (K - i₀))) →
      ‖((plaquetteHolonomy (Pi.single · 1)
          (fun b ↦ finestAverage L N i₀ U b fun j (V : LevelField ι n L N (j + 1)) ↦
            𝓐 (towerSize L N j) V) p₀ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ α₀ + 2 * C₀ * α₀ ^ 2 ∧
        α₀ + 2 * C₀ * α₀ ^ 2 ≤ 2 * α₀ := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ := h𝓐.exists_norm_plaquetteHolonomy_finestAverage_sub_one_le hL
  refine ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ K i₀ hi₀K hM hN3 U α₀ hα₀ hCα hϖ p₀ hU ↦ ⟨?_, ?_⟩⟩
  · have key := h N K i₀ hi₀K hM hN3 U α₀ hα₀ hCα hϖ p₀ hU i₀ le_rfl hi₀K p₀
      fun x hx ↦ by rwa [towerIndex_self]
    rwa [Nat.sub_self, mul_zero, pow_zero, div_one] at key
  · have h1 : 2 * C₀ * α₀ ^ 2 = 2 * (C₀ * α₀) * α₀ := by ring
    have h2 : 2 * (C₀ * α₀) * α₀ ≤ 2 * (1 / 3) * α₀ :=
      mul_le_mul_of_nonneg_right (by linarith) hα₀
    linarith

/-! ### Witnesses and instances -/

omit [Fintype ι] in
/-- **The plaquettes of a small special unitary field**: if `Z` is traceless Hermitian with
`‖Z l‖ ≤ θ` on every link, every plaquette of `exp (i Z)` is within `4 θ` of `1`. -/
theorem norm_plaquetteHolonomy_specialUnitaryField_sub_one_le_four_mul {K : ℕ}
    (Z : LatticeLink (ι → ZMod K) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
    (ht : Z ∈ tracelessFields n (LatticeLink (ι → ZMod K) ι)) {θ : ℝ} (hθ : ∀ l, ‖Z l‖ ≤ θ)
    (p : LatticePlaquette (ι → ZMod K) ι) :
    ‖((plaquetteHolonomy (Pi.single · 1) (specialUnitaryField Z hZ ht) p :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ 4 * θ := by
  rw [← coe_plaquetteHolonomy_comp_toUnitary, plaquetteHolonomy_eq_pathHolonomy]
  have h := norm_pathHolonomy_sub_one_le (e := (Pi.single · 1))
    (U := Matrix.specialUnitaryGroup.toUnitary ∘ specialUnitaryField Z hZ ht) (η := θ)
    (x := p.site) (w := plaquetteWord p) fun l _ ↦ by
      have hs : star (Z l) = Z l := by
        have := congrFun hZ l
        rwa [fieldStar_apply] at this
      have hsa : Z l ∈ selfAdjoint (Matrix n n ℂ) := selfAdjoint.mem_iff.2 hs
      have h1 := Unitary.norm_expUnitary_sub_one_le (⟨Z l, hsa⟩ : selfAdjoint (Matrix n n ℂ))
      rw [selfAdjoint.expUnitary_coe] at h1
      have h2 : ‖(⟨Z l, hsa⟩ : selfAdjoint (Matrix n n ℂ))‖ = ‖Z l‖ := rfl
      exact h1.trans (h2.trans_le (hθ l))
  have hlen : ((plaquetteWord p).length : ℝ) = 4 := by simp [plaquetteWord]
  rwa [hlen] at h

/-- **Witness of the premises of Proposition 2 for a member**: every small finest field
`exp (i Z₀)`, `Z₀` traceless Hermitian with `4 ‖Z₀‖ ≤ α₀ / L^{2(K - i₀)}` on every link, has every
finest plaquette within `α₀ η²` of `1` ((52) on the whole torus), so (54) holds for it at every
plaquette of level `i₀`. -/
theorem IsBlockAverage.exists_norm_plaquetteHolonomy_finestAverage_specialUnitaryField_sub_one_le
    (hL : 2 ≤ L)
    {𝓐 : (M : ℕ) → (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      LatticeLink (ι → ZMod M) ι → Matrix.specialUnitaryGroup n ℂ}
    (h𝓐 : IsBlockAverage L M₀ 𝓐) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K i₀ : ℕ), i₀ ≤ K →
      M₀ ≤ towerSize L N i₀ → 3 ≤ towerSize L N i₀ →
      ∀ (Z₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ)
        (hZ₀ : fieldStar Z₀ = Z₀)
        (ht₀ : Z₀ ∈ tracelessFields n (LatticeLink (ι → ZMod (towerSize L N K)) ι)) (α₀ : ℝ),
        0 ≤ α₀ → C₀ * α₀ ≤ 1 / 3 → 2 * α₀ ≤ ϖ₀ →
        (∀ l, 4 * ‖Z₀ l‖ ≤ α₀ / (L : ℝ) ^ (2 * (K - i₀))) →
        ∀ p₀ : LatticePlaquette (ι → ZMod (towerSize L N i₀)) ι,
        ‖((plaquetteHolonomy (Pi.single · 1)
            (fun b ↦ finestAverage L N i₀ (specialUnitaryField Z₀ hZ₀ ht₀) b
              fun j (V : LevelField ι n L N (j + 1)) ↦ 𝓐 (towerSize L N j) V) p₀ :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ α₀ + 2 * C₀ * α₀ ^ 2 := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ :=
    h𝓐.exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_two_mul hL
  refine ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ K i₀ hi₀K hM hN3 Z₀ hZ₀ ht₀ α₀ hα₀ hCα hϖ hZ p₀ ↦
    (h N K i₀ hi₀K hM hN3 _ α₀ hα₀ hCα hϖ p₀ fun q _ ↦ ?_).1⟩
  have h4 := norm_plaquetteHolonomy_specialUnitaryField_sub_one_le_four_mul Z₀ hZ₀ ht₀
    (θ := α₀ / (L : ℝ) ^ (2 * (K - i₀)) / 4) (fun l ↦ by linarith [hZ l]) q
  linarith

/-- **CMP 98 Proposition 2 (54) at the double-contour average (0.4) of CMP 109** (the member at
`M₀ = 1`, `isBlockAverage_torusSpecialUnitaryBlockAverageMap`), every dimension and every `n`, on
the cone `B^{K-i₀}` of `p₀`, with the constants of the class theorem (existential; the carrier's
explicit form at (0.4) on the read cone is `norm_plaquetteHolonomy_finestAverage_sub_one_le_of_
near`, `C₀ = 432 κ²`). -/
theorem exists_norm_plaquetteHolonomy_finestAverage_torusSpecialUnitaryBlockAverageMap_sub_one_le
    (hL : 2 ≤ L) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K i₀ : ℕ), i₀ ≤ K →
      3 ≤ towerSize L N i₀ →
      ∀ (U : LevelField ι n L N K) (α₀ : ℝ), 0 ≤ α₀ → C₀ * α₀ ≤ 1 / 3 → 2 * α₀ ≤ ϖ₀ →
      ∀ p₀ : LatticePlaquette (ι → ZMod (towerSize L N i₀)) ι,
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∀ x ∈ q.corners (Pi.single · 1), towerIndex L N K i₀ x ∈ p₀.corners (Pi.single · 1)) →
          ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * (K - i₀))) →
      ‖((plaquetteHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N i₀ U b) p₀ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ α₀ + 2 * C₀ * α₀ ^ 2 := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ := (isBlockAverage_torusSpecialUnitaryBlockAverageMap (ι := ι)
    (n := n) (L := L)).exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_two_mul hL
  exact ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ K i₀ hi₀K hN3 U α₀ hα₀ hCα hϖ p₀ hU ↦
    (h N K i₀ hi₀K NeZero.one_le hN3 U α₀ hα₀ hCα hϖ p₀ hU).1⟩

/-- **CMP 98 Proposition 2 (54) at the Lie-mean `𝓜`** (the member at `M₀ = 3`,
`isBlockAverage_lieMeanExtendedBlockAverageMap`), at every threshold `IsLieMeanThreshold ι n L ω`,
every rank and every dimension, along the tower `fun j ↦ 𝓜 (towerSize L N j)` (YM4's
`extendedAverage` at `N = 2`), from a coarsest level of side `≥ 3`. -/
theorem exists_norm_plaquetteHolonomy_finestAverage_lieMeanExtendedBlockAverageMap_sub_one_le
    (hL : 2 ≤ L) {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N] (K i₀ : ℕ), i₀ ≤ K →
      3 ≤ towerSize L N i₀ →
      ∀ (U : LevelField ι n L N K) (α₀ : ℝ), 0 ≤ α₀ → C₀ * α₀ ≤ 1 / 3 → 2 * α₀ ≤ ϖ₀ →
      ∀ p₀ : LatticePlaquette (ι → ZMod (towerSize L N i₀)) ι,
      (∀ q : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        (∀ x ∈ q.corners (Pi.single · 1), towerIndex L N K i₀ x ∈ p₀.corners (Pi.single · 1)) →
          ‖((plaquetteHolonomy (Pi.single · 1) U q : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ α₀ / (L : ℝ) ^ (2 * (K - i₀))) →
      ‖((plaquetteHolonomy (Pi.single · 1)
          (fun b ↦ finestAverage L N i₀ U b fun j (V : LevelField ι n L N (j + 1)) ↦
            lieMeanExtendedBlockAverageMap ω L (towerSize L N j) V) p₀ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ α₀ + 2 * C₀ * α₀ ^ 2 := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ := (isBlockAverage_lieMeanExtendedBlockAverageMap
    hT).exists_norm_plaquetteHolonomy_finestAverage_sub_one_le_two_mul hL
  exact ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ K i₀ hi₀K hN3 U α₀ hα₀ hCα hϖ p₀ hU ↦
    (h N K i₀ hi₀K hN3 hN3 U α₀ hα₀ hCα hϖ p₀ hU).1⟩

/-- **CMP 98 Proposition 1 (51) at the Lie-mean `𝓜`, at every threshold** (the instance of
`IsBlockAverage.exists_norm_plaquetteHolonomy_sub_one_le` at
`isBlockAverage_lieMeanExtendedBlockAverageMap`): every rank `n`, every dimension (the YM4 case
`d = 4`, `SU(2)`, included), coarse tori of side `≥ 3`, the printed leading constant `L²`, an
existential constant and radius. Thresholds exist at every rank (`isLieMeanThreshold_of_lt`,
`eventually_isLieMeanThreshold`). -/
theorem exists_norm_plaquetteHolonomy_lieMeanExtendedBlockAverageMap_sub_one_le_of_threshold
    {ω : ℝ} (hT : IsLieMeanThreshold ι n L ω) :
    ∃ C₀ ϖ₀ : ℝ, 0 ≤ C₀ ∧ 0 < ϖ₀ ∧ ∀ (N : ℕ) [NeZero N], 3 ≤ N →
      ∀ (p' : LatticePlaquette (ι → ZMod N) ι)
        (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) (ϖ : ℝ),
        (∀ p : LatticePlaquette (ι → ZMod (L * N)) ι,
          (∀ x ∈ p.corners (Pi.single · 1), torusBlockIndex L N x ∈ p'.corners (Pi.single · 1)) →
            ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ ≤ ϖ) → ϖ ≤ ϖ₀ →
        ‖((plaquetteHolonomy (Pi.single · 1) (lieMeanExtendedBlockAverageMap ω L N W) p' :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤ (L : ℝ) ^ 2 * ϖ + C₀ * ϖ ^ 2 := by
  obtain ⟨C₀, ϖ₀, hC₀, hϖ₀, h⟩ :=
    (isBlockAverage_lieMeanExtendedBlockAverageMap hT).exists_norm_plaquetteHolonomy_sub_one_le
  exact ⟨C₀, ϖ₀, hC₀, hϖ₀, fun N _ hN ↦ h N hN hN⟩

end LatticeGauge
