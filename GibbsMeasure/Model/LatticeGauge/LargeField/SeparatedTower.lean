/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Data.ZMod.TorusSupDist
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainStep

/-!
# The tower rules `𝔯₁`, `𝔯₂` of YM3

`YM3/YM3_main.tex` @5d883a6 (YM3), §"Separated towers", L2217–2245: fix powers `𝔐, R₁, M₁` of
`L`. A tower of a region `Ω = Ω_i` (a union of cubes of level `i`) to depth `n` is the decreasing
sequence `Ω_i ⊃ ⋯ ⊃ Ω_{i+n}` in which `Ω_{q+1}` is the largest union of the specified cubes of
level `q + 1` inside `Ω_q` satisfying the condition of the rule (lengths in level-`i` units):

* `𝔯₁` (L2234–2236): the `𝔐`-cubes of level `q + 1` at distance `> R₁ 𝔐 L^{q-i}` from `Ω_qᶜ`;
* `𝔯₂` (L2238–2240): the `M₁`-cubes of level `q + 1` at distance `≥ M₁ L^{q+1-i}` from `Ω_qᶜ`;

"the union is empty when the required cubes do not exist" (L2242).

* `LatticeGauge.LargeField.TowerRule`: the two rules, with the cube side `TowerRule.cubeSide`
  and the admission `TowerRule.Admits` of a cube by a site distance.
* `LatticeGauge.LargeField.ruleTower r L 𝔐 R₁ M₁ i Ω₀`: the tower of the rule `r` of the region
  `Ω₀` of level `i`, on the bare torus `(ℤ/T)^ι`, at all depths (index `t` is the level `i + t`;
  a truncation to depth `n` is `truncatedDomains … n`).
* `mem_ruleTower_succ`, `ruleTower_succ_subset` (the sequence decreases), witnesses
  `ruleTower_univ` (the whole torus is its own tower when the cubes exist) and
  `ruleTower_succ_empty`.
* `IsSeparatedTower ι T L 𝔐 R₁ i n Ω`: **the separation condition of `𝔯₁`** (L2246–2253,
  eq:tower-separation) to depth `n`; witness `isSeparatedTower_const_univ_iff` (the constant
  whole-torus sequence is separated exactly when the `𝔐`-cubes exist, L2254–2256);
  `isSeparatedTower_ruleTower`: **both rules satisfy it** (L2253–2257) for `𝔐 ∣ M₁`,
  `R₁ 𝔐 ≤ M₁`, `0 < M₁`, `2 ≤ L`, from a region of level `i` that is a union of `𝔐`-cubes.
* `maximalTower L 𝔐 R₁ N' k Y`: **the maximal tower over a region** `Ω_•(Y)` (YM3 L37666–37670,
  L38443, L48807): `Ω₀(Y) = Y` and the `𝔯₁` tower (the level-`(q+1)` `𝔐`-cubes in `Ω_q(Y)` at
  distance `> R₁ 𝔐 ξ_q` from its complement) on the depth-`k` tower over `(ℤ/N')^ι`, truncated
  after depth `k` (`truncatedDomains`); `maximalTower_zero`, `maximalTower_succ_subset`, witness
  `maximalTower_univ`. At a step `k → k + 1` of the depth-`K` tower, `N' = towerSize L N (K - k)`.

## The source reading (bare units)

* An `s`-cube at level `q` has bare side `s L^q` (L2226–2228). The cubes are those of the carrier
  partition with corners on the multiples of the side (`(x μ).val / (s L^q)`, as `cubeIndex`).
  For `L` odd a family of corner partitions of sides `L^a`, `a ≤ A`, is YM3's centred family
  (L13710–13711) translated by `(L^A - 1)/2`: one corner family for all the sides used is one
  translate of the centred one, and the source fixes the partitions without their origin (L34977).
  The cubes exist exactly when their bare side divides the torus side (the source's
  `s ≤ L^{m+K-q}` at the torus side `2 L^{m+K}`, `L` odd).
* Lengths in level-`i` units are `L^i` bare units: the thresholds are `R₁ 𝔐 L^q` and `M₁ L^{q+1}`
  bare units, whatever `i`.
* Regions are closed cube unions and complements are closed (L30163–30164, "Complements are
  closed; distance to the empty set is infinite"): a bare site stands for its closed unit cell
  (walls at half-integers, L13710). Two cells at sites at torus sup distance `d ≥ 1` are at sup
  distance `d - 1`, and a cube inside `Ω_q` has all sites outside `Ω_q` at distance `≥ 1`. So
  "distance from `Ω_qᶜ` `> R₁ 𝔐 L^q`" reads `R₁ 𝔐 L^q + 1 < d`, and "`≥ M₁ L^{q+1}`" reads
  `M₁ L^{q+1} + 1 ≤ d`, for every site of the cube and every site outside `Ω_q` (vacuous when
  `Ω_q` is the torus). The source's own check (Proposition `prop:explicit-tower`, L2296–2300:
  `D(Δ) ∈ s_q ℤ ∪ {∞}` for unions of cubes at the scale `s_q`) is the cell reading.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

/-- **The two tower rules** of YM3 (L2232–2241). -/
inductive TowerRule
  /-- `𝔯₁`: the `𝔐`-cubes at distance `> R₁ 𝔐 L^{q-i}` from the complement (L2234–2236). -/
  | one
  /-- `𝔯₂`: the `M₁`-cubes at distance `≥ M₁ L^{q+1-i}` from the complement (L2238–2240). -/
  | two
  deriving DecidableEq

namespace TowerRule

/-- The side of the cubes of a rule, in units of their level: `𝔐` for `𝔯₁`, `M₁` for `𝔯₂`. -/
def cubeSide (𝔐 M₁ : ℕ) : TowerRule → ℕ
  | one => 𝔐
  | two => M₁

/-- **The admission of a cube of level `q + 1`** by the torus sup distance `d` (bare units) of one
of its sites to a site outside `Ω_q`: `R₁ 𝔐 L^q + 1 < d` for `𝔯₁` (the cells are at distance
`d - 1 > R₁ 𝔐 L^q`) and `M₁ L^{q+1} + 1 ≤ d` for `𝔯₂` (distance `d - 1 ≥ M₁ L^{q+1}`). -/
def Admits (L 𝔐 R₁ M₁ q d : ℕ) : TowerRule → Prop
  | one => R₁ * 𝔐 * L ^ q + 1 < d
  | two => M₁ * L ^ (q + 1) + 1 ≤ d

instance (L 𝔐 R₁ M₁ q d : ℕ) (r : TowerRule) : Decidable (r.Admits L 𝔐 R₁ M₁ q d) := by
  cases r <;> unfold Admits <;> infer_instance

end TowerRule

section Rule

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {T : ℕ} [NeZero T]

/-- **The tower of a rule** (YM3 L2223–2245) of the region `Ω₀` of level `i` on the bare torus
`(ℤ/T)^ι`: index `t` is the level `i + t`; `Ω_{t+1}` is the union of the cubes of the rule of level
`i + t + 1` (bare side `cubeSide · L^{i+t+1}`, corners on its multiples) that exist (the side
divides `T`), lie in `Ω_t`, and whose sites are admitted (`TowerRule.Admits` at level `i + t`)
by their distance to every site outside `Ω_t`. -/
noncomputable def ruleTower (r : TowerRule) (L 𝔐 R₁ M₁ i : ℕ) (Ω₀ : Finset (ι → ZMod T)) :
    ℕ → Finset (ι → ZMod T)
  | 0 => Ω₀
  | t + 1 => by
    classical
    exact univ.filter fun x ↦ r.cubeSide 𝔐 M₁ * L ^ (i + t + 1) ∣ T ∧
      ∀ y : ι → ZMod T, (∀ μ, (y μ).val / (r.cubeSide 𝔐 M₁ * L ^ (i + t + 1)) =
          (x μ).val / (r.cubeSide 𝔐 M₁ * L ^ (i + t + 1))) →
        y ∈ ruleTower r L 𝔐 R₁ M₁ i Ω₀ t ∧
          ∀ z ∉ ruleTower r L 𝔐 R₁ M₁ i Ω₀ t,
            r.Admits L 𝔐 R₁ M₁ (i + t) (ZMod.torusSupDist y z)

@[simp]
theorem ruleTower_zero (r : TowerRule) (L 𝔐 R₁ M₁ i : ℕ) (Ω₀ : Finset (ι → ZMod T)) :
    ruleTower r L 𝔐 R₁ M₁ i Ω₀ 0 = Ω₀ :=
  rfl

theorem mem_ruleTower_succ {r : TowerRule} {L 𝔐 R₁ M₁ i : ℕ} {Ω₀ : Finset (ι → ZMod T)}
    {t : ℕ} {x : ι → ZMod T} :
    x ∈ ruleTower r L 𝔐 R₁ M₁ i Ω₀ (t + 1) ↔ r.cubeSide 𝔐 M₁ * L ^ (i + t + 1) ∣ T ∧
      ∀ y : ι → ZMod T, (∀ μ, (y μ).val / (r.cubeSide 𝔐 M₁ * L ^ (i + t + 1)) =
          (x μ).val / (r.cubeSide 𝔐 M₁ * L ^ (i + t + 1))) →
        y ∈ ruleTower r L 𝔐 R₁ M₁ i Ω₀ t ∧
          ∀ z ∉ ruleTower r L 𝔐 R₁ M₁ i Ω₀ t,
            r.Admits L 𝔐 R₁ M₁ (i + t) (ZMod.torusSupDist y z) := by
  classical
  simp only [ruleTower, mem_filter, mem_univ, true_and]

/-- **The tower decreases** (YM3 L2229–2231: "a decreasing sequence"). -/
theorem ruleTower_succ_subset (r : TowerRule) (L 𝔐 R₁ M₁ i : ℕ) (Ω₀ : Finset (ι → ZMod T))
    (t : ℕ) : ruleTower r L 𝔐 R₁ M₁ i Ω₀ (t + 1) ⊆ ruleTower r L 𝔐 R₁ M₁ i Ω₀ t :=
  fun x hx ↦ ((mem_ruleTower_succ.1 hx).2 x fun _ ↦ rfl).1

/-- **Witness: the whole torus is its own tower** when the cubes of every level exist (YM3
L2256–2258: "the constant whole-torus sequence … its complementary regions are empty and all gaps
are infinite"). -/
theorem ruleTower_univ (r : TowerRule) (L 𝔐 R₁ M₁ i : ℕ)
    (h : ∀ t, r.cubeSide 𝔐 M₁ * L ^ (i + t + 1) ∣ T) (t : ℕ) :
    ruleTower r L 𝔐 R₁ M₁ i (univ : Finset (ι → ZMod T)) t = univ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    refine eq_univ_of_forall fun x ↦ mem_ruleTower_succ.2 ⟨h t, fun y _ ↦ ?_⟩
    rw [ih]
    exact ⟨mem_univ y, fun z hz ↦ absurd (mem_univ z) hz⟩

/-- The tower of the empty region is empty after its first member. -/
theorem ruleTower_succ_empty (r : TowerRule) (L 𝔐 R₁ M₁ i t : ℕ) :
    ruleTower r L 𝔐 R₁ M₁ i (∅ : Finset (ι → ZMod T)) (t + 1) = ∅ := by
  induction t with
  | zero =>
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    simpa using ((mem_ruleTower_succ.1 hx).2 x fun _ ↦ rfl).1
  | succ t ih =>
    refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    have h := ((mem_ruleTower_succ.1 hx).2 x fun _ ↦ rfl).1
    rw [ih] at h
    simp at h

/-! ### The separation condition (eq:tower-separation) -/

/-- Two sites in one cube of side `a` lie in one cube of every side `b` that `a` divides (corner
partitions: the cube of side `b` is a union of cubes of side `a`). -/
theorem div_eq_div_of_dvd {a b m m' : ℕ} (hab : a ∣ b) (h : m / a = m' / a) : m / b = m' / b := by
  obtain ⟨c, rfl⟩ := hab
  rw [← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, h]

variable (ι T) in
/-- **The separation condition of `𝔯₁`** (YM3 L2246–2253, eq:tower-separation) of a sequence `Ω`
of bare-site regions from level `i` to depth `n`, for the powers `L, 𝔐, R₁`: it decreases; every
member `Ω_t` (`t ≤ n`) is a union of `𝔐`-cubes of level `i + t` (bare side `𝔐 L^{i+t}`, corners
on its multiples) and is empty when these cubes do not exist (the side does not divide the torus
side); and `dist_∞(Ω_tᶜ, Ω_{t+1}) > R₁ 𝔐 L^{i+t}` in the closed-cell reading of `TowerRule.Admits`
(`R₁ 𝔐 L^{i+t} + 1 < d` for the torus sup distance `d` of the sites). -/
def IsSeparatedTower (L 𝔐 R₁ i n : ℕ) (Ω : ℕ → Finset (ι → ZMod T)) : Prop :=
  (∀ t < n, Ω (t + 1) ⊆ Ω t) ∧
    (∀ t ≤ n, (∀ x ∈ Ω t, ∀ y : ι → ZMod T,
        (∀ μ, (y μ).val / (𝔐 * L ^ (i + t)) = (x μ).val / (𝔐 * L ^ (i + t))) → y ∈ Ω t) ∧
      (¬ 𝔐 * L ^ (i + t) ∣ T → Ω t = ∅)) ∧
    ∀ t < n, ∀ x ∈ Ω (t + 1), ∀ z ∉ Ω t, R₁ * 𝔐 * L ^ (i + t) + 1 < ZMod.torusSupDist x z

/-- **Witness: the constant whole-torus sequence is separated exactly when the cubes exist**
(YM3 L2254–2256: "The constant whole-torus sequence satisfies the condition exactly when
`𝔐 ≤ L^{m+K-i-n}`; then its complementary regions are empty and all gaps are infinite"). -/
theorem isSeparatedTower_const_univ_iff (L 𝔐 R₁ i n : ℕ) :
    IsSeparatedTower ι T L 𝔐 R₁ i n (fun _ ↦ univ) ↔ ∀ t ≤ n, 𝔐 * L ^ (i + t) ∣ T := by
  constructor
  · intro h t ht
    by_contra hd
    have he := (h.2.1 t ht).2 hd
    exact (Finset.univ_nonempty (α := ι → ZMod T)).ne_empty he
  · intro h
    exact ⟨fun _ _ ↦ subset_rfl, fun t ht ↦ ⟨fun _ _ y _ ↦ mem_univ y,
      fun hd ↦ absurd (h t ht) hd⟩, fun _ _ _ _ z hz ↦ absurd (mem_univ z) hz⟩

/-- A member of a rule tower contains, with a site, every site in the same cube of any side that
divides the side of the rule. -/
theorem mem_ruleTower_succ_of_div_eq {r : TowerRule} {L 𝔐 R₁ M₁ i : ℕ}
    {Ω₀ : Finset (ι → ZMod T)} {t s : ℕ} (hs : s ∣ r.cubeSide 𝔐 M₁) {x y : ι → ZMod T}
    (hx : x ∈ ruleTower r L 𝔐 R₁ M₁ i Ω₀ (t + 1))
    (hy : ∀ μ, (y μ).val / (s * L ^ (i + t + 1)) = (x μ).val / (s * L ^ (i + t + 1))) :
    y ∈ ruleTower r L 𝔐 R₁ M₁ i Ω₀ (t + 1) := by
  have hsd : s * L ^ (i + t + 1) ∣ r.cubeSide 𝔐 M₁ * L ^ (i + t + 1) := mul_dvd_mul_right hs _
  obtain ⟨hT, hall⟩ := mem_ruleTower_succ.1 hx
  refine mem_ruleTower_succ.2 ⟨hT, fun y' hy' ↦ hall y' fun μ ↦ ?_⟩
  exact (hy' μ).trans (div_eq_div_of_dvd hsd (hy μ))

/-- **Both tower rules satisfy the separation condition of `𝔯₁`** (YM3 L2253–2257: "Both tower
rules satisfy this condition. Indeed … `M₁ L^{q+1-i} ≥ R₁ 𝔐 L^{q+1-i} > R₁ 𝔐 L^{q-i}`. Every
`M₁`-cube is a union of `𝔐`-cubes."): for a region `Ω₀` of level `i` that is a union of `𝔐`-cubes
of level `i`, empty when they do not exist, the tower of either rule to any depth `n` is separated,
for `𝔐 ∣ M₁`, `R₁ 𝔐 ≤ M₁`, `0 < M₁` and `2 ≤ L` (the source's powers `𝔐, R₁, M₁` of `L`,
`M₁ ≥ R₁ 𝔐`). -/
theorem isSeparatedTower_ruleTower (r : TowerRule) {L 𝔐 R₁ M₁ i : ℕ} (hL : 2 ≤ L)
    (h𝔐 : 𝔐 ∣ M₁) (hM : R₁ * 𝔐 ≤ M₁) (hM₁ : 0 < M₁) {Ω₀ : Finset (ι → ZMod T)}
    (hcube : ∀ x ∈ Ω₀, ∀ y : ι → ZMod T,
      (∀ μ, (y μ).val / (𝔐 * L ^ i) = (x μ).val / (𝔐 * L ^ i)) → y ∈ Ω₀)
    (hempty : ¬ 𝔐 * L ^ i ∣ T → Ω₀ = ∅) (n : ℕ) :
    IsSeparatedTower ι T L 𝔐 R₁ i n (ruleTower r L 𝔐 R₁ M₁ i Ω₀) := by
  have hside : 𝔐 ∣ r.cubeSide 𝔐 M₁ := by
    cases r
    exacts [dvd_rfl, h𝔐]
  refine ⟨fun t _ ↦ ruleTower_succ_subset r L 𝔐 R₁ M₁ i Ω₀ t, fun t _ ↦ ?_,
    fun t _ x hx z hz ↦ ?_⟩
  · rcases t with _ | t
    · exact ⟨hcube, hempty⟩
    refine ⟨fun x hx y hy ↦ mem_ruleTower_succ_of_div_eq hside hx hy, fun hd ↦ ?_⟩
    refine eq_empty_of_forall_notMem fun x hx ↦ hd ?_
    exact (mul_dvd_mul_right hside _).trans (mem_ruleTower_succ.1 hx).1
  · have hadm := ((mem_ruleTower_succ.1 hx).2 x fun _ ↦ rfl).2 z hz
    cases r with
    | one => exact hadm
    | two =>
      change M₁ * L ^ (i + t + 1) + 1 ≤ _ at hadm
      have hpos : 0 < M₁ * L ^ (i + t) := Nat.mul_pos hM₁ (pow_pos (by omega) _)
      have h1 : R₁ * 𝔐 * L ^ (i + t) ≤ M₁ * L ^ (i + t) := Nat.mul_le_mul_right _ hM
      have h2 : M₁ * L ^ (i + t) < M₁ * L ^ (i + t + 1) := by
        rw [pow_succ, ← mul_assoc]
        exact lt_mul_of_one_lt_right hpos (by omega)
      change R₁ * 𝔐 * L ^ (i + t) + 1 < _
      omega

end Rule

/-! ### The maximal tower over a region -/

section Maximal

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

/-- **The maximal tower over a region** `Ω_•(Y)` (YM3 §"Connected coefficients of the form",
L37666–37670: "For a grain region `Y`, let `Ω₀(Y) = Y` and form its maximal separated tower by
retaining at stage `q + 1` the level-`(q+1)` `𝔐`-cubes contained in `Ω_q(Y)` and at distance
strictly greater than `R₁ 𝔐 ξ_q` from its complement"; the normalizer's `𝖠_Y`, L38443; the
regional forms, L48807): on the depth-`k` tower over `(ℤ/N')^ι` (bare sites
`(ℤ/towerSize L N' k)^ι`, levels `0, …, k`), the `𝔯₁` tower (`ruleTower`, from the bare level;
`M₁` is not read by `𝔯₁`) of the bare sites `Y`, truncated after depth `k` (`truncatedDomains`,
`Ω_{k+1} = ∅`, YM3 L30155). At a step `k → k + 1` of the depth-`K` tower, `N' = towerSize L N
(K - k)`, and the construction's powers are `𝔐` and `R₁ = L^{r₁'}`. -/
noncomputable def maximalTower (L 𝔐 R₁ N' k : ℕ) [NeZero (towerSize L N' k)]
    (Y : Finset (ι → ZMod (towerSize L N' k))) : ℕ → Finset (ι → ZMod (towerSize L N' k)) :=
  truncatedDomains (ruleTower TowerRule.one L 𝔐 R₁ 0 0 Y) k

/-- The maximal tower starts at the region: `Ω₀(Y) = Y`. -/
@[simp]
theorem maximalTower_zero (L 𝔐 R₁ N' k : ℕ) [NeZero (towerSize L N' k)]
    (Y : Finset (ι → ZMod (towerSize L N' k))) : maximalTower L 𝔐 R₁ N' k Y 0 = Y := by
  simp [maximalTower, truncatedDomains]

/-- **The maximal tower decreases.** -/
theorem maximalTower_succ_subset (L 𝔐 R₁ N' k : ℕ) [NeZero (towerSize L N' k)]
    (Y : Finset (ι → ZMod (towerSize L N' k))) (q : ℕ) :
    maximalTower L 𝔐 R₁ N' k Y (q + 1) ⊆ maximalTower L 𝔐 R₁ N' k Y q := by
  simp only [maximalTower, truncatedDomains]
  split_ifs with h1 h2
  all_goals first
    | exact ruleTower_succ_subset _ _ _ _ _ _ _ _
    | exact Finset.empty_subset _
    | omega

/-- **Witness: the maximal tower over the whole torus** is the whole torus up to depth `k`, when
the `𝔐`-cubes of the levels `1, …, k` exist (YM3 L2256–2258). -/
theorem maximalTower_univ (L 𝔐 R₁ N' k : ℕ) [NeZero (towerSize L N' k)]
    (h : ∀ t, 𝔐 * L ^ (0 + t + 1) ∣ towerSize L N' k) {q : ℕ} (hq : q ≤ k) :
    maximalTower L 𝔐 R₁ N' k (Finset.univ : Finset (ι → ZMod (towerSize L N' k))) q =
      Finset.univ := by
  simp only [maximalTower, truncatedDomains, hq, ↓reduceIte]
  exact ruleTower_univ TowerRule.one L 𝔐 R₁ 0 0 h q

end Maximal

end LatticeGauge.LargeField
