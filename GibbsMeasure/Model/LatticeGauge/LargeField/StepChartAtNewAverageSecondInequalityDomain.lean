/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.StepChartAtNewAverageSecondInequality
public import GibbsMeasure.Model.LatticeGauge.ComplexTowerRegionDomain

/-!
# The one-row bound under both inequalities at the rows of the region of a domain sequence

RV152-c. A REDUCTION to the one-row statement at its own constants, with the costs L² displayed.
Its plaquette hypothesis on the domains is not compared with the class (3.35) by any compiled
statement: the class implies it only for domains whose layers are covered by cubes of the class
and with α₀ small against M, and the plaquette bound does not give the class uniformly in j.
Rows are the links of level i with their base site in Λ_{K−i}; the bonds of Λ_j with their base
site outside it are not covered. The constants are chosen after the algebra. This is not
"(3.81) on Λ_j at the class of the print".

Said first: a REDUCTION to the one-row statement
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality` of
`LF/StepChartAtNewAverageSecondInequality` (its constants are obtained from it, not chosen
again), composed with the thickness of the layers of a domain sequence. WEAKER than CMP 99b (3.81)
on `Λ_j` (PDF p. 406) at the class of the print in: HERMITIAN fields; the rows of `Λ_{K-i}` one
at a time, for every level `i < K`; the constants of the one-row statement with the costs `L²`
displayed (the plaquette bound at `ε / L²`, `α₁ ≤ c₀ / L²`, the constant `C L²`); the layer
thickness stated as a hypothesis with a displayed `R M`.

The thickness is CMP 96 (2.2) (PDF p. 224): "`(L^jη)⁻¹ dist(Ω_j^c, Ω_{j+1}) > RM`, `M` is a size of
big blocks and `R` is a big positive integer which will be fixed later", in force for CMP 99b by
PDF p. 393: "The only change we make is that the sequence (2.1) starts with `Ω_0` … The condition
(2.2) is unchanged." The carrier's form is `IsDomainSequence.separated` with `ϱ = RM` at fine
spacing `1`; the ball of the one-row statement around the embedded site of a row of `Λ_{K-i}`
lies in `Ω_{K-i-1}` once `(ρ + 1) L ≤ ϱ` (`mem_domain_of_torusDist_levelEmbedN_le`), where
(3.37) and (52) hold at index `K - i - 1`: larger by `L` (field) and `L²` (plaquettes, gradient)
than at index `K - i`. That is the cost `L²`.

* `exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_domainSequence`
-/

@[expose] public section

open scoped Real

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

variable (A) in
/-- RV152-c. A REDUCTION to the one-row statement at its own constants, with the costs L² displayed.
Its plaquette hypothesis on the domains is not compared with the class (3.35) by any compiled
statement: the class implies it only for domains whose layers are covered by cubes of the class
and with α₀ small against M, and the plaquette bound does not give the class uniformly in j.
Rows are the links of level i with their base site in Λ_{K−i}; the bonds of Λ_j with their base
site outside it are not covered. The constants are chosen after the algebra. This is not
"(3.81) on Λ_j at the class of the print".

Said first: a REDUCTION to the one-row statement
`exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality` (its constants
`ε`, `c₀`, `C` are obtained from it), composed with the thickness of the domains. WEAKER than CMP
99b (3.81) on `Λ_j` at the class of the print (PDF pp. 396, 406) in: HERMITIAN
fields (the complex form and `F*_{2,j}` are not stated); one row at a time; the two inequalities of
(3.37) at the carrier's units, `‖Y‖ ≤ α₁ L^{-j}` and `‖∇_U Y‖ ≤ α₁ L^{-2j}` on the links based in
`Ω_j`, every `j ≤ K`; the costs `L²` displayed (`ε / L²`, `α₁ ≤ c₀ / L²`, `C L²`); the thickness
`(ρ + 1) L ≤ ϱ`, `ρ = 6 d² + (10 d + 10) L + 2 d + 7`, a hypothesis (CMP 96 (2.2), PDF p. 224, in
force by CMP 99b PDF p. 393, with `ϱ = RM`); the contours `contourFamily` of CMP 109 (0.4); the
middle member of (3.81) and the analyticity in `A` are not stated.

**The one-row bound at every row of `Λ_{K-i}` of a domain sequence**: for `L ≥ 2` and
finite-dimensional `A` there are `ε > 0`, `c₀ > 0`, `C ≥ 0` such that for every torus and depth
with the three volume conditions, every domain sequence with `(ρ + 1) L ≤ ϱ`, every background `U`
with `‖U(∂p) - 1‖ ≤ (ε / L²) (L^j)⁻²` for the plaquettes based in `Ω_j`, every Hermitian `Y` and
`α₁ ≥ 0` with `‖Y‖ ≤ α₁ (L^j)⁻¹` and the forward covariant difference at most `α₁ (L^j)⁻²` on the
links based in `Ω_j` (every `j ≤ K`) and `α₁ ≤ c₀ / L²`, every level `i < K`, every link `c` of
level `i` with its site in `Λ_{K-i}` and every `Z`,
`‖P_i(e^{iY} U) Z (c) - P_i(U) Z (c)‖ ≤ C L² α₁ Q″_{K-i}‖Z‖(c)`. -/
theorem exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_domainSequence
    [FiniteDimensional ℂ A] {L : ℕ} [NeZero L] (hL : 2 ≤ L) :
    ∃ ε > (0 : ℝ), ∃ c₀ > (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (N K : ℕ) [NeZero N], 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
        12 * Fintype.card ι ^ 2 + 2 * Fintype.card ι + 4 ≤ N →
        2 * ((2 * Fintype.card ι + 3) * L + 1) ≤ L * N →
      ∀ (M : ℕ) (ϱ : ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
        IsDomainSequence L N K M ϱ Ω →
        (6 * (Fintype.card ι : ℝ) ^ 2 + (10 * Fintype.card ι + 10) * L + 2 * Fintype.card ι + 7 +
          1) * L ≤ ϱ →
      ∀ U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A,
        (∀ j, j ≤ K → ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι, p.site ∈ Ω j →
          ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
            ε / (L : ℝ) ^ 2 * ((L : ℝ) ^ j)⁻¹ ^ 2) →
      ∀ (Y : FineField ι A L N K) (α₁ : ℝ), 0 ≤ α₁ →
        (∀ j, j ≤ K → ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι, l.site ∈ Ω j →
          ‖(Y l : A)‖ ≤ α₁ * ((L : ℝ) ^ j)⁻¹) →
        (∀ j, j ≤ K → ∀ (ν : ι) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι),
          l.site ∈ Ω j →
          ‖covariantGrad (Pi.single · 1) 1 U (fun l ↦ (Y l : A)) ν l‖ ≤
            α₁ * ((L : ℝ) ^ j)⁻¹ ^ 2) →
        α₁ ≤ c₀ / (L : ℝ) ^ 2 →
      ∀ i, i < K → ∀ c : LatticeLink (ι → ZMod (towerSize L N i)) ι,
        c.site ∈ levelSites L N K Ω i → ∀ Z : FineField ι A L N K,
        ‖(towerBlockSumAverageNormalized contourFamily (twistField U Y) i Z c : A) -
            towerBlockSumAverageNormalized contourFamily U i Z c‖ ≤
          C * (L : ℝ) ^ 2 * α₁ *
            (((L : ℝ) ^ (Fintype.card ι * (K - i)))⁻¹ *
              blockPairSum (towerIndex L N K i) (fun l ↦ ‖Z l‖) c) := by
  obtain ⟨ε, hε, c₀, hc₀, C, hC, H⟩ :=
    exists_norm_towerBlockSumAverageNormalized_twistField_sub_le_of_secondInequality (ι := ι) A hL
  refine ⟨ε, hε, c₀, hc₀, C, hC, fun N K _ hN₁ hN₂ hN₃ M ϱ Ω hΩ hϱ U hU Y α₁ hα₁ hY₁ hY₂ hα₁c
    i hiK c hc Z ↦ ?_⟩
  have hLR : (2 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  have hLne : (L : ℝ) ≠ 0 := hL0.ne'
  have hP0 : (0 : ℝ) < (L : ℝ) ^ (K - i) := pow_pos hL0 _
  have hP1 : (1 : ℝ) ≤ (L : ℝ) ^ (K - i) := one_le_pow₀ (by linarith)
  have hQ0 : (0 : ℝ) < (L : ℝ) ^ (K - i - 1) := pow_pos hL0 _
  have hpow : (L : ℝ) ^ (K - i) = L * (L : ℝ) ^ (K - i - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hPQ : ((L : ℝ) ^ (K - i))⁻¹ = (L : ℝ)⁻¹ * ((L : ℝ) ^ (K - i - 1))⁻¹ := by
    rw [hpow, mul_inv]
  have hj : K - i - 1 ≤ K := by omega
  have hyc : towerIndex L N K i (levelEmbedN L N K i c.site) = c.site :=
    towerIndex_levelEmbedN hiK.le c.site
  -- the ball of the row lies in the domain of index `K - i - 1`
  have hmem : ∀ x : ι → ZMod (towerSize L N K),
      torusDist x (levelEmbedN L N K i c.site) ≤
        (6 * (Fintype.card ι : ℝ) ^ 2 + (10 * Fintype.card ι + 10) * L + 2 * Fintype.card ι +
          7) * (L : ℝ) ^ (K - i) + 1 → x ∈ Ω (K - i - 1) := fun x hx ↦
    mem_domain_of_torusDist_levelEmbedN_le hΩ hiK hc hϱ (by
      calc torusDist x (levelEmbedN L N K i c.site) ≤
            (6 * (Fintype.card ι : ℝ) ^ 2 + (10 * Fintype.card ι + 10) * L +
              2 * Fintype.card ι + 7) * (L : ℝ) ^ (K - i) + 1 := hx
        _ ≤ (6 * (Fintype.card ι : ℝ) ^ 2 + (10 * Fintype.card ι + 10) * L +
              2 * Fintype.card ι + 7) * (L : ℝ) ^ (K - i) + (L : ℝ) ^ (K - i) := by linarith
        _ = (6 * (Fintype.card ι : ℝ) ^ 2 + (10 * Fintype.card ι + 10) * L +
              2 * Fintype.card ι + 7 + 1) * (L : ℝ) ^ (K - i) := by ring)
  have he0 : 0 ≤ (L : ℝ) ^ 2 * α₁ * ((L : ℝ) ^ (K - i))⁻¹ :=
    mul_nonneg (mul_nonneg (pow_nonneg hL0.le 2) hα₁) (inv_nonneg.2 hP0.le)
  refine (H N K hN₁ hN₂ hN₃ U i hiK.le c (levelEmbedN L N K i c.site) hyc (fun p hp ↦ ?_) Y
    ((L : ℝ) ^ 2 * α₁ * ((L : ℝ) ^ (K - i))⁻¹) he0 (fun l hl ↦ ?_) (fun ν l hl ↦ ?_) ?_
    Z).trans (le_of_eq ?_)
  · -- (52) at the row's scale from the plaquette bound at index `K - i - 1`
    have h := hU (K - i - 1) hj p (hmem _ (by linarith))
    calc _ ≤ ε / (L : ℝ) ^ 2 * ((L : ℝ) ^ (K - i - 1))⁻¹ ^ 2 := h
      _ = ε * ((L : ℝ) ^ (K - i))⁻¹ ^ 2 := by
        rw [hpow]
        ring
  · -- the first inequality at index `K - i - 1`: `L` times the row's scale
    have h := hY₁ (K - i - 1) hj l (hmem _ hl)
    have hq : 0 ≤ α₁ * ((L : ℝ) ^ (K - i - 1))⁻¹ := mul_nonneg hα₁ (inv_nonneg.2 hQ0.le)
    calc _ ≤ α₁ * ((L : ℝ) ^ (K - i - 1))⁻¹ := h
      _ ≤ L * (α₁ * ((L : ℝ) ^ (K - i - 1))⁻¹) := le_mul_of_one_le_left hq (by linarith)
      _ = ((L : ℝ) * (L : ℝ)⁻¹) * (L * (α₁ * ((L : ℝ) ^ (K - i - 1))⁻¹)) := by
        rw [mul_inv_cancel₀ hLne, one_mul]
      _ = (L : ℝ) ^ 2 * α₁ * ((L : ℝ) ^ (K - i))⁻¹ := by
        rw [hPQ]
        ring
  · -- the second inequality at index `K - i - 1`: `L²` times the row's scale
    have h := hY₂ (K - i - 1) hj ν l (hmem _ hl)
    calc _ ≤ α₁ * ((L : ℝ) ^ (K - i - 1))⁻¹ ^ 2 := h
      _ = ((L : ℝ) * (L : ℝ)⁻¹) ^ 2 * (α₁ * ((L : ℝ) ^ (K - i - 1))⁻¹ ^ 2) := by
        rw [mul_inv_cancel₀ hLne, one_pow, one_mul]
      _ = (L : ℝ) ^ 2 * α₁ * ((L : ℝ) ^ (K - i))⁻¹ * ((L : ℝ) ^ (K - i))⁻¹ := by
        rw [hPQ]
        ring
  · -- the smallness: `L² α₁ ≤ c₀`
    rw [inv_mul_cancel_right₀ hP0.ne']
    have h2 := (le_div_iff₀ (pow_pos hL0 2)).1 hα₁c
    linarith [mul_comm ((L : ℝ) ^ 2) α₁]
  · rw [inv_mul_cancel_right₀ hP0.ne']
    ring

end LatticeGauge
