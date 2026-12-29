/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvatureOnDefinedEdgeTwin

/-!
# The premises of the leaf with a torus configuration: the carrier companions

T. Bałaban, CMP 102 (1985), 277–309, Theorem 1 (p. 279) with (7) on p. 278; the class of
CMP 99a p. 77 ("a set of all gauge field configurations U on T_η"). The owed lgt leaf
`exists_minimalOrbit_and_unique_criticalOrbit_of_torusConfiguration` (text certified by review
RV114 A3, coordinator ruling 34 item 1) has two premises on the data `Φ` of the domains `Ω′`
(`truncatedDomains Ω k`):

* (P1) `MixedCurvatureSmallOnDefinedOf Ω′ ε₁ Φ` at the double-contour average (0.4) of CMP 109;
* (P2), NOT PRINTED (a READING of (7) on the plaquettes of `Λ_0` with a bond outside `Λ_0`, through
  a configuration on the torus): a field `W` equal to the data on the bonds of `Λ_0`
  (`retainedBonds` at the finest level) whose mixed plaquettes of the finest level are within `ε₁`
  of `1`.

Every statement here is at a generic sequence `Ω`, so that `Ω := truncatedDomains Ω k` is one
instantiation, with the premises in the token shape of the leaf.

* `MixedCurvatureSmall.onDefinedOf_and_exists_torusConfiguration`: the premise
  `MixedCurvatureSmall` of the pinned leaf `exists_minimalOrbit_and_unique_criticalOrbit` implies
  (P1) and (P2), with `W` the data extended by `1` (`extendRetained`): the carrier half of "the new
  leaf implies the pinned leaf".
* `exists_flat_torusConfiguration_not_mixedCurvatureSmall`: on a cube domain sequence (a proper
  first domain), the data of a flat field satisfy (P1) and (P2) (`W` the flat field) at every
  `ε₁ > 0` and violate `MixedCurvatureSmall` at every `ε₁ ≤ ‖w - 1‖`.
* `exists_edge_not_exists_torusConfiguration`: the guard `exists_edge_not_exists_mixedPlaquette_lt`
  in the leaf's objects (`K = k = 0`, `truncatedDomains Ω 0`, the (0.4) maps): at the data of
  Example X, (P1) holds at every `ε₁ > 0` and (P2) fails once `2 ε₁ ≤ ‖w - 1‖`.
* At depth `0` (`truncatedDomains Ω 0`, every `K`): (P2) gives a field with the data `Φ`
  (`mixedData_truncatedDomains_zero_eq_of_forall_apply_eq`) whose plaquettes meeting `Ω₀` are
  within `ε₁` of `1` (`isMixedPlaquette_truncatedDomains_zero_last`), hence a field of the class
  with a link observable below its threshold (`mem_domainRegularSet_zero_of_torusConfiguration`).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **On the finest level the mixed link is the data extended by `1`** (`mixedLink` reads the
average of a finer level only below the finest level). -/
theorem mixedLink_last (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (Φ : MixedField ι n L N K Ω) :
    mixedLink Ω Φ (Fin.last K) = extendRetained Ω Φ (Fin.last K) := by
  funext b
  unfold mixedLink extendRetained
  split_ifs with h₁ h₂
  · rfl
  · simp at h₂
  · rfl

/-- **(P2) from the premise of the pinned leaf** (CMP 102b (7) read through the data extended by
the unit field off `Λ_0`): if `MixedCurvatureSmall Ω ε₁ Φ`, the data extended by `1`
(`extendRetained` at the finest level) is a field on the torus equal to the data on the bonds of
`Λ_0` whose mixed plaquettes of the finest level are within `ε₁` of `1`. -/
theorem MixedCurvatureSmall.exists_torusConfiguration
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ε₁ : ℝ} {Φ : MixedField ι n L N K Ω}
    (h : MixedCurvatureSmall Ω ε₁ Φ) :
    ∃ W : LevelField ι n L N K,
      (∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (hb : b ∈ retainedBonds L N K Ω (Fin.last K)),
        W b = Φ (Fin.last K) ⟨b, hb⟩) ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        IsMixedPlaquette Ω (Fin.last K) p →
          ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ < ε₁ := by
  refine ⟨extendRetained Ω Φ (Fin.last K), fun b hb ↦ ?_, fun p hp ↦ ?_⟩
  · simp only [extendRetained, hb, ↓reduceDIte]
  · have key : mixedHolonomy Ω Φ (Fin.last K) p =
        plaquetteHolonomy (Pi.single · 1) (extendRetained Ω Φ (Fin.last K)) p := by
      unfold mixedHolonomy
      rw [mixedLink_last]
    have h' := h (Fin.last K) p hp
    rw [key] at h'
    exact h'

/-- **The premise of the pinned leaf implies both premises of the leaf with a torus
configuration** (the carrier half of "the new leaf implies the pinned leaf"; review RV114 A3,
coordinator ruling 34 item 1 (b)): `MixedCurvatureSmall Ω ε₁ Φ` gives (P1)
`MixedCurvatureSmallOnDefinedOf` at the double-contour average (0.4)
(`MixedCurvatureSmallOf.mixedCurvatureSmallOnDefinedOf`) and (P2) with `W` the data extended by
`1` (`MixedCurvatureSmall.exists_torusConfiguration`), in the token shape of the leaf at
`Ω := truncatedDomains Ω k`. -/
theorem MixedCurvatureSmall.onDefinedOf_and_exists_torusConfiguration
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ε₁ : ℝ} {Φ : MixedField ι n L N K Ω}
    (h : MixedCurvatureSmall Ω ε₁ Φ) :
    MixedCurvatureSmallOnDefinedOf Ω ε₁ Φ
        (fun j (U : LevelField ι n L N (j + 1)) ↦
          torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) ∧
      ∃ W : LevelField ι n L N K,
        (∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι)
            (hb : b ∈ retainedBonds L N K Ω (Fin.last K)),
          W b = Φ (Fin.last K) ⟨b, hb⟩) ∧
        ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
          IsMixedPlaquette Ω (Fin.last K) p →
            ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ) - 1‖ < ε₁ :=
  ⟨MixedCurvatureSmallOf.mixedCurvatureSmallOnDefinedOf h, h.exists_torusConfiguration⟩

/-- **Both premises of the leaf with a torus configuration hold where the pinned premise fails**
(the witness of review RV114 A3, "the flat data with `W` the flat field"). At every depth `K`,
block factor `L`, cube side `1 ≤ Mc` below the side of the finest torus, separation `ϱ` and
truncation `k`, the sequence with `Ω₀` the cube of side `Mc` at the origin and `Ω_j = ∅` for
`j ≥ 1` is a domain sequence whose first domain is not the torus, and for every `w ∈ SU(n)` there
is a flat field `V` (every plaquette holonomy `1`) whose data `Φ` after `k` steps satisfy, at every
`ε₁ > 0`, (P1) `MixedCurvatureSmallOnDefinedOf` at the (0.4) maps and (P2) (with `W := V`), and
violate the pinned premise `MixedCurvatureSmall` once `ε₁ ≤ ‖w - 1‖`. The leaf's domain sequences
are the case `Mc = L ^ m₁`, `ϱ = L ^ r L ^ m₁`. Not witnessed here: non-flat data, `Ω₁ ≠ ∅`. -/
theorem exists_flat_torusConfiguration_not_mixedCurvatureSmall {Mc : ℕ} {μ ν : ι}
    (hμν : μ < ν) (hMc : 1 ≤ Mc) (hMcT : Mc < towerSize L N K) (ϱ : ℝ) (k : ℕ)
    (w : Matrix.specialUnitaryGroup n ℂ) :
    ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)), IsDomainSequence L N K Mc ϱ Ω ∧
      Ω 0 ≠ univ ∧ ∃ V : LevelField ι n L N K,
        (∀ q, plaquetteHolonomy (Pi.single · 1) V q = 1) ∧
        ∃ Φ : MixedField ι n L N K (truncatedDomains Ω k),
          Φ = (fun i b ↦ mixedData (truncatedDomains Ω k) V i b) ∧
          ∀ ε₁ : ℝ, 0 < ε₁ →
            MixedCurvatureSmallOnDefinedOf (truncatedDomains Ω k) ε₁ Φ
              (fun j (U : LevelField ι n L N (j + 1)) ↦
                torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) ∧
            (∃ W : LevelField ι n L N K,
              (∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι)
                  (hb : b ∈ retainedBonds L N K (truncatedDomains Ω k) (Fin.last K)),
                W b = Φ (Fin.last K) ⟨b, hb⟩) ∧
              ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
                IsMixedPlaquette (truncatedDomains Ω k) (Fin.last K) p →
                  ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
                    Matrix n n ℂ) - 1‖ < ε₁) ∧
            (ε₁ ≤ ‖(w : Matrix n n ℂ) - 1‖ →
              ¬ MixedCurvatureSmall (truncatedDomains Ω k) ε₁ Φ) := by
  obtain ⟨Ω, hseq, hne, V, hflat, hdef, hnot⟩ :=
    exists_flat_mixedCurvatureSmallOnDefinedOf_not_mixedCurvatureSmall hμν hMc hMcT ϱ k w
  refine ⟨Ω, hseq, hne, V, hflat, _, rfl, fun ε₁ hε₁ ↦
    ⟨hdef ε₁ hε₁, ⟨V, fun b hb ↦ ?_, fun p _ ↦ ?_⟩, hnot ε₁⟩⟩
  · exact (finestAverage_self_apply V b).symm
  · rw [hflat p]
    simpa using hε₁

/-- **A plaquette meeting `Ω₀` is a mixed plaquette of the finest level at depth `0`**: for the
domains truncated after `0` steps every corner in `Ω₀` has layer `0` and `Ω₁` is empty. -/
theorem isMixedPlaquette_truncatedDomains_zero_last
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι}
    (hp : p.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))) :
    IsMixedPlaquette (truncatedDomains Ω 0) (Fin.last K) p := by
  have hm : ∀ y : ι → ZMod (towerSize L N K), y ∈ (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
      y ∈ (truncatedDomains Ω 0 (K - K)).image (towerIndex L N K K) := by
    intro y hy
    simp only [Nat.sub_self, truncatedDomains, le_refl, ↓reduceIte]
    exact Finset.mem_image.2 ⟨y, hy, towerIndex_self y⟩
  refine ⟨?_, Or.inr ⟨?_, ?_, ?_, ?_⟩⟩
  · rcases hp with h | h | h | h
    · exact Or.inl (hm _ h)
    · exact Or.inr (Or.inl (hm _ h))
    · exact Or.inr (Or.inr (Or.inl (hm _ h)))
    · exact Or.inr (Or.inr (Or.inr (hm _ h)))
  all_goals simp [truncatedDomains]

/-- **(P2) fixes the data at depth `0`**: for the domains truncated after `0` steps the retained
bonds are those of the finest level, so a field equal to the data `Φ` on them has the data `Φ`. -/
theorem mixedData_truncatedDomains_zero_eq_of_forall_apply_eq
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {Φ : MixedField ι n L N K (truncatedDomains Ω 0)} {W : LevelField ι n L N K}
    (hW : ∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (hb : b ∈ retainedBonds L N K (truncatedDomains Ω 0) (Fin.last K)),
      W b = Φ (Fin.last K) ⟨b, hb⟩) :
    (fun i b ↦ mixedData (truncatedDomains Ω 0) W i b) = Φ := by
  funext i b
  have hi : K ≤ (i : ℕ) := le_of_mem_retainedBonds le_rfl (fun j hj ↦ by
    simp only [truncatedDomains, ite_eq_right_iff]
    intro h
    omega) b.2
  obtain rfl : i = Fin.last K := Fin.ext (le_antisymm (Nat.le_of_lt_succ i.2) hi)
  change finestAverage L N K W b.1 = _
  rw [finestAverage_self_apply]
  exact hW b.1 b.2

/-- **(P2) gives a field of the class at depth `0`**: a field `W` whose mixed plaquettes of the
finest level for the domains truncated after `0` steps are within `ε₁` of `1` lies in the class
`domainRegularSet … Ω′ 0 Ω₀` (any `Ω′`: at layer count `0` every layer is `0`) at every plaquette
threshold `ε` with `ε₁ ≤ ε 0`, for every link observable `S` below `εl 0` on the links meeting
`Ω₀`. -/
theorem mem_domainRegularSet_zero_of_torusConfiguration
    {Ω Ω' : ℕ → Finset (ι → ZMod (towerSize L N K))} {ε₁ : ℝ} {W : LevelField ι n L N K}
    (hW : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      IsMixedPlaquette (truncatedDomains Ω 0) (Fin.last K) p →
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖ < ε₁)
    {S : (LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary (Matrix n n ℂ)) →
      LatticeLink (ι → ZMod (towerSize L N K)) ι → Matrix n n ℂ} {ε εl : ℕ → ℝ}
    (hε : ε₁ ≤ ε 0)
    (hS : ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
      l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
        ‖S (toUnitaryLevelField W) l‖ < εl 0) :
    toUnitaryLevelField W ∈ domainRegularSet (Pi.single · 1) S L ε εl Ω' 0
      (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
  have hs : levelSpacing L 0 = 1 := by simp [levelSpacing]
  refine ⟨fun p hp ↦ ?_, fun l hl ↦ ?_⟩
  · rw [Nat.le_zero.1 (plaquetteLayer_le _ 0 Ω' p), hs, one_pow, mul_one]
    have hmap : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p =
        Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) W p) := by
      simp only [toUnitaryLevelField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
    rw [hmap, Matrix.specialUnitaryGroup.coe_toUnitary]
    exact (hW p (isMixedPlaquette_truncatedDomains_zero_last hp)).trans_le hε
  · rw [Nat.le_zero.1 (linkLayer_le _ 0 Ω' l), hs, one_pow, mul_one]
    exact hS l hl

/-- **The guard of the leaf with a torus configuration, in the leaf's objects** (review RV114 A3
and finding F6; the guard `exists_edge_not_exists_mixedPlaquette_lt` restated at
`truncatedDomains Ω 0`, the double-contour average (0.4) and the leaf's data map, `K = k = 0`).
For directions `μ < ν < κ`, a cube side `1 ≤ Mc`, a torus of side `N ≥ 3 Mc + 1`, any separation
`ϱ` and any `w ∈ SU(n)`: on the two-column domain sequence of Example X (not the torus) the data
`Φ` of the field `V` of Example X satisfy (P1) at every `ε₁ > 0`, and (P2) fails once
`2 ε₁ ≤ ‖w - 1‖`: Example X makes the leaf void there, it does not refute it. -/
theorem exists_edge_not_exists_torusConfiguration {μ ν κ : ι} (hμν : μ < ν) (hνκ : ν < κ)
    {Mc : ℕ} (hMc : 1 ≤ Mc) (hN : 3 * Mc + 1 ≤ N) (ϱ : ℝ)
    (w : Matrix.specialUnitaryGroup n ℂ) :
    ∃ Ω : ℕ → Finset (ι → ZMod (towerSize L N 0)), IsDomainSequence L N 0 Mc ϱ Ω ∧
      Ω 0 ≠ univ ∧ ∃ V : LevelField ι n L N 0,
        ∃ Φ : MixedField ι n L N 0 (truncatedDomains Ω 0),
          Φ = (fun i b ↦ mixedData (truncatedDomains Ω 0) V i b) ∧
          ∀ ε₁ : ℝ, 0 < ε₁ →
            MixedCurvatureSmallOnDefinedOf (truncatedDomains Ω 0) ε₁ Φ
              (fun j (U : LevelField ι n L N (j + 1)) ↦
                torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) ∧
            (2 * ε₁ ≤ ‖(w : Matrix n n ℂ) - 1‖ → ¬ ∃ W : LevelField ι n L N 0,
              (∀ (b : LatticeLink (ι → ZMod (towerSize L N 0)) ι)
                  (hb : b ∈ retainedBonds L N 0 (truncatedDomains Ω 0) (Fin.last 0)),
                W b = Φ (Fin.last 0) ⟨b, hb⟩) ∧
              ∀ p : LatticePlaquette (ι → ZMod (towerSize L N 0)) ι,
                IsMixedPlaquette (truncatedDomains Ω 0) (Fin.last 0) p →
                  ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
                    Matrix n n ℂ) - 1‖ < ε₁) := by
  obtain ⟨Ω, hseq, hΩe, hne, V, hdef, hemp⟩ :=
    exists_edge_mixedCurvatureSmallOnDefinedOf_notMem_domainRegularSet (L := L) hμν hνκ hMc hN ϱ
      (fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) w
  have htr := truncatedDomains_eq_self_of_forall_eq_empty hΩe 0
  have hdef' : ∀ ε₁ : ℝ, 0 < ε₁ → MixedCurvatureSmallOnDefinedOf (truncatedDomains Ω 0) ε₁
      (fun i b ↦ mixedData (truncatedDomains Ω 0) V i b)
      (fun j (U : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) := by
    rw [htr]
    exact hdef
  have hemp' : ∀ ε₁ : ℝ, 2 * ε₁ ≤ ‖(w : Matrix n n ℂ) - 1‖ → ∀ U : LevelField ι n L N 0,
      (fun i b ↦ mixedData (truncatedDomains Ω 0) U i b) =
        (fun i b ↦ mixedData (truncatedDomains Ω 0) V i b) →
      toUnitaryLevelField U ∉ domainRegularSet (Pi.single · 1) (fun _ _ ↦ (0 : Matrix n n ℂ)) L
        (fun _ ↦ ε₁) (fun _ ↦ 1) (truncatedDomains Ω 0) 0
        (Ω 0 : Set (ι → ZMod (towerSize L N 0))) := by
    rw [htr]
    exact fun ε₁ hε ↦ hemp (fun _ _ ↦ 0) (fun _ ↦ ε₁) (fun _ ↦ 1) hε
  refine ⟨Ω, hseq, hne, V, _, rfl, fun ε₁ hε₁ ↦ ⟨hdef' ε₁ hε₁, fun hε ⟨W, hWd, hWp⟩ ↦ ?_⟩⟩
  refine hemp' ε₁ hε W (mixedData_truncatedDomains_zero_eq_of_forall_apply_eq hWd)
    (mem_domainRegularSet_zero_of_torusConfiguration hWp le_rfl fun l _ ↦ ?_)
  simp

end LatticeGauge.LargeField
