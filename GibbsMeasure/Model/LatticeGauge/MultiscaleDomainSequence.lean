/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.DomainSequence
public import GibbsMeasure.Model.LatticeGauge.TruncatedResponseTower

/-!
# Bałaban's domain sequences are separated multiscale geometries

The multiscale propagator bounds on the torus `(ℤ/n)^ι` (`LatticeGauge.Multiscale`) take two
hypotheses on the domains: the geometry `IsMultiscaleGeometry L k Ω` (`L ≥ 1`, `L ^ k ∣ n`, nested
domains, `Ω j` a union of blocks of side `L ^ j`) and the separation
`∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1), ϱ L^j < dist x y` (packaged with `ϱ > 1` as
`TruncatedResponseTower`). This file proves that **Bałaban's domain sequences satisfy both**, on
the finest torus of the tower `(ℤ/L^k N)^ι`:

* `IsDomainSequence.isMultiscaleGeometry`, `IsDomainSequence.separated_of_one_le`, and
  `IsDomainSequence.toTruncatedResponseTower` (T. Bałaban, CMP 99 (1985), 75, (1.3)–(1.4): `Ω_j` a
  union of cubes of side `M₁ L^j`, `(L^j η)^{-1} dist(Ω_j^c, Ω_{j+1}) > R M₁`, `ϱ = R M₁`);
* the maximal domain sequences of CMP 109 (1987), condition (iv) (`maximalDomains`), for every
  `X` a union of cubes of side `M`: `isMultiscaleGeometry_maximalDomains`,
  `separated_maximalDomains`;
* **Bałaban's parameter range**: CMP 99 (1.4) takes `R` "a sufficiently large positive integer (a
  power of `L`), so that all the theorems on propagators in [2, 4] hold for `R M₁`", and CMP 99
  Sect. F assumes `L^{-1} R M > 2 d R₁ M₁` for its cube sequences. A lower bound `C ≤ ϱ` of the
  separation by any constant `C = C(d, L)`, such as the one of the multiscale slice, is met by
  `R = L^m` for `m` large (`exists_le_pow_mul`, `exists_maximalDomains_le_separation`).
-/

@[expose] public section

open Finset SimpleGraph

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N k M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N k))}

local notation "𝕋" n => addCayley (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))

omit [Fintype ι] in
/-- **A domain sequence is a multiscale geometry** (CMP 99 (1985), 75, (1.3)–(1.4)): the domains
are nested, each `Ω j` is a union of blocks of side `L ^ j`, and `L ^ k` divides the side
`L^k N` of the finest torus. -/
theorem IsDomainSequence.isMultiscaleGeometry (hΩ : IsDomainSequence L N k M ϱ Ω) :
    Multiscale.IsMultiscaleGeometry L k Ω where
  one_le := NeZero.one_le
  pow_dvd := ⟨N, towerSize_eq k⟩
  nested j _ hj := hΩ.antitone j hj
  block _ _ hj _ _ h hx := hΩ.mem_of_blockCorner_eq (NeZero.pos L) hj h hx

omit [Fintype ι] [NeZero L] [NeZero N] in
/-- **The separation of a domain sequence** in the form of the multiscale bounds (`1 ≤ j < k`). -/
theorem IsDomainSequence.separated_of_one_le (hΩ : IsDomainSequence L N k M ϱ Ω) :
    ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((𝕋 (towerSize L N k)).dist x y : ℝ) :=
  fun j _ hj ↦ hΩ.separated j hj

/-- **A domain sequence with `ϱ > 1` is a truncated response tower** on the finest torus. -/
noncomputable def IsDomainSequence.toTruncatedResponseTower (hΩ : IsDomainSequence L N k M ϱ Ω)
    (hϱ : 1 < ϱ) : TruncatedResponseTower ι where
  L := L
  depth := k
  n := towerSize L N k
  neZero := ⟨by rw [towerSize_eq]; exact mul_ne_zero (pow_ne_zero _ (NeZero.ne L)) (NeZero.ne N)⟩
  Ω := Ω
  ϱ := ϱ
  geom := hΩ.isMultiscaleGeometry
  one_lt_ϱ := hϱ
  sep := hΩ.separated_of_one_le

/-- **The maximal domain sequences are multiscale geometries** (CMP 109 (1987), condition (iv)),
for `X` a union of cubes of side `M` and `ϱ ≥ 0`. -/
theorem isMultiscaleGeometry_maximalDomains (hϱ : 0 ≤ ϱ)
    {X : Finset (ι → ZMod (towerSize L N k))}
    (hX : ∀ x y : ι → ZMod (towerSize L N k),
      (∀ μ, (x μ).val / (M * L ^ 0) = (y μ).val / (M * L ^ 0)) → x ∈ X → y ∈ X) :
    Multiscale.IsMultiscaleGeometry L k (maximalDomains L N M ϱ X) :=
  (isDomainSequence_maximalDomains hϱ hX).isMultiscaleGeometry

/-- **The maximal domain sequences are separated** in the form of the multiscale bounds. -/
theorem separated_maximalDomains (hϱ : 0 ≤ ϱ) {X : Finset (ι → ZMod (towerSize L N k))}
    (hX : ∀ x y : ι → ZMod (towerSize L N k),
      (∀ μ, (x μ).val / (M * L ^ 0) = (y μ).val / (M * L ^ 0)) → x ∈ X → y ∈ X) :
    ∀ j, 1 ≤ j → j < k → ∀ x ∉ maximalDomains L N M ϱ X j,
      ∀ y ∈ maximalDomains L N M ϱ X (j + 1),
        ϱ * (L : ℝ) ^ j < ((𝕋 (towerSize L N k)).dist x y : ℝ) :=
  (isDomainSequence_maximalDomains hϱ hX).separated_of_one_le

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
/-- **Bałaban's separations `R M₁`, `R` a power of `L`, exceed every constant**: for `L ≥ 2`,
`M₁ ≥ 1` and every `C`, some `R = L^m` has `C ≤ R M₁`. -/
theorem exists_le_pow_mul {M₁ : ℕ} (hL : 2 ≤ L) (hM₁ : 1 ≤ M₁) (C : ℝ) :
    ∃ m : ℕ, C ≤ ((L ^ m * M₁ : ℕ) : ℝ) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < L by exact_mod_cast hL)
  refine ⟨m, hm.le.trans ?_⟩
  push_cast
  have : (1 : ℝ) ≤ M₁ := by exact_mod_cast hM₁
  have h0 : (0 : ℝ) ≤ (L : ℝ) ^ m := by positivity
  nlinarith

/-- **Bałaban's maximal domain sequences meet every separation constant** (CMP 99 (1.4) with
`R = L^m` large, CMP 109 (iv)): for `L ≥ 2`, `M₁ ≥ 1`, every `C` and every `X` a union of cubes
of side `M`, there is `R = L^m` such that the maximal domain sequence of `X` with `ϱ = R M₁` is a
separated multiscale geometry with `C ≤ ϱ`. -/
theorem exists_maximalDomains_le_separation {M₁ : ℕ} (hL : 2 ≤ L) (hM₁ : 1 ≤ M₁) (C : ℝ)
    {X : Finset (ι → ZMod (towerSize L N k))}
    (hX : ∀ x y : ι → ZMod (towerSize L N k),
      (∀ μ, (x μ).val / (M * L ^ 0) = (y μ).val / (M * L ^ 0)) → x ∈ X → y ∈ X) :
    ∃ m : ℕ, C ≤ ((L ^ m * M₁ : ℕ) : ℝ) ∧
      Multiscale.IsMultiscaleGeometry L k (maximalDomains L N M ((L ^ m * M₁ : ℕ) : ℝ) X) ∧
      ∀ j, 1 ≤ j → j < k → ∀ x ∉ maximalDomains L N M ((L ^ m * M₁ : ℕ) : ℝ) X j,
        ∀ y ∈ maximalDomains L N M ((L ^ m * M₁ : ℕ) : ℝ) X (j + 1),
          ((L ^ m * M₁ : ℕ) : ℝ) * (L : ℝ) ^ j < ((𝕋 (towerSize L N k)).dist x y : ℝ) := by
  obtain ⟨m, hm⟩ := exists_le_pow_mul hL hM₁ C
  have h0 : (0 : ℝ) ≤ ((L ^ m * M₁ : ℕ) : ℝ) := Nat.cast_nonneg _
  exact ⟨m, hm, isMultiscaleGeometry_maximalDomains h0 hX, separated_maximalDomains h0 hX⟩

end LatticeGauge
