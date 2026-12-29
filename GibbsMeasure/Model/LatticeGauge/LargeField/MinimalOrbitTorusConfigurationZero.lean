/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvatureTorusConfiguration
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbit

/-!
# The leaf with a torus configuration at depth `0`

T. Bałaban, CMP 102 (1985), 277–309, Theorem 1 (p. 279), the problem (5)–(6) with the data of
`𝔅_k`, at `k = 0`; the class of CMP 99a p. 77 with Bałaban's `D⋆ ∂U` (CMP 102b (2)). A PARTIAL
PROOF of the owed lgt leaf `exists_minimalOrbit_and_unique_criticalOrbit_of_torusConfiguration`
(text certified by review RV114 A3; coordinator ruling 34): its conclusion at the depth `k = 0`.
At depth `0` the domains truncated after `0` steps are `Ω₀` alone: the retained bonds are the links
of the finest torus meeting `Ω₀`, the data fix them, and the action (5) reads only the plaquettes
`p ⊂ Ω₀`, all of whose links meet `Ω₀`; so the action is constant on the fibre of the data, every
field of the class in the fibre is minimal and critical, and two such fields agree on the links
meeting `Ω₀` (the orbit clause with `u = 1`). The field of premise (P2) is in the class once
`B₃ ≥ max(1, 2(d - 1))`, `d = |ι|`: its plaquettes meeting `Ω₀` are below `ε₁`, and `D⋆ ∂U` at a
link meeting `Ω₀` is a sum of `2(d - 1)` differences of such plaquettes
(`norm_plaquetteDivergence_le_card_sub_one_of_meets`).

* `exists_minimalOrbit_of_torusConfiguration_zero`: the conclusion of the leaf from `∃ U` on, at
  `k = 0`, every `K`, every `Ω`, every `ε₀ ≥ B₃ ε₁`, from (P2) and `0 < ε₁` only.
* `exists_minimalOrbit_and_unique_criticalOrbit_of_torusConfiguration_zero`: the leaf's whole
  text with `∀ k ≤ K` replaced by `k = 0`, at `M₁₀ = 1`, `R₁ = 0`, `a₁ = 1`,
  `B₃ = a₀ = max(1, 2(d - 1))`.

What remains for `k ≥ 1`: there `Ω₁` is not empty, the coarse data are averages and not link
values, and the action is not constant on the fibre: the content of CMP 102b Theorem 1. It is proved
at the premise `MixedCurvatureSmall` (`…LargeField.VariationalTheorem`), hence for `Ω₀` the torus;
from (P1) and (P2) at a proper `Ω₀` it is owed.
-/

@[expose] public section

open Filter Topology Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N]

/-- **`D⋆ ∂U` from the `2(d - 1)` plaquettes through its link** (the sharpening of
`norm_plaquetteDivergence_le_of_meets`: the term `ν = μ` of `plaquetteDivergence_apply`
vanishes): if the plaquettes with both end points of `l` as corners are within `δ` of `1`, then
`‖D⋆ ∂U(l)‖ ≤ (|ι| - 1) · 2δ` at the unit spacing. -/
theorem norm_plaquetteDivergence_le_card_sub_one_of_meets {X A : Type*} [AddCommGroup X]
    [CStarAlgebra A] (e : ι → X) {δ : ℝ} (hδ : 0 ≤ δ) (W : LatticeLink X ι → unitary A)
    (l : LatticeLink X ι)
    (hW : ∀ p : LatticePlaquette X ι, p.Meets e {l.site} → p.Meets e {l.site + e l.dir} →
      ‖((plaquetteHolonomy e W p : unitary A) : A) - 1‖ ≤ δ) :
    ‖plaquetteDivergence e 1 W l‖ ≤ ((Fintype.card ι : ℝ) - 1) * (2 * δ) := by
  have key (a b u : unitary A) (ha : ‖(a : A) - 1‖ ≤ δ) (hb : ‖(b : A) - 1‖ ≤ δ) :
      ‖((u⁻¹ * a * u : unitary A) : A) - (b : A)‖ ≤ 2 * δ := by
    calc ‖((u⁻¹ * a * u : unitary A) : A) - (b : A)‖
        = ‖(((u⁻¹ * a * u : unitary A) : A) - 1) - ((b : A) - 1)‖ := by congr 1; abel
      _ ≤ ‖((u⁻¹ * a * u : unitary A) : A) - 1‖ + ‖(b : A) - 1‖ := norm_sub_le _ _
      _ ≤ 2 * δ := by rw [CStarRing.norm_coe_unitary_inv_mul_mul_sub_one]; linarith
  have herase : ∀ F : ι → A, F l.dir = 0 →
      ‖∑ ν, F ν‖ ≤ ∑ ν ∈ Finset.univ.erase l.dir, ‖F ν‖ := by
    intro F hF
    rw [← Finset.sum_erase _ hF]
    exact norm_sum_le _ _
  rw [plaquetteDivergence_apply, inv_one, one_smul]
  refine (herase _ (by simp)).trans ?_
  calc _ ≤ ∑ _ν ∈ Finset.univ.erase l.dir, 2 * δ := Finset.sum_le_sum fun ν _ ↦ ?_
    _ = _ := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_pred (Fintype.card_pos_iff.2 ⟨l.dir⟩)]
  split_ifs with h h'
  · refine key _ _ _ (hW ⟨l.site - e ν, ν, l.dir, h⟩ ?_ ?_) (hW ⟨l.site, ν, l.dir, h⟩ ?_ ?_)
    · exact Or.inr (Or.inl (Set.mem_singleton_iff.2 (sub_add_cancel _ _)))
    · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.2 (by dsimp only; abel))))
    · exact Or.inl (Set.mem_singleton _)
    · exact Or.inr (Or.inr (Or.inl (Set.mem_singleton _)))
  · rw [norm_neg]
    refine key _ _ _ (hW ⟨l.site - e ν, l.dir, ν, h'⟩ ?_ ?_) (hW ⟨l.site, l.dir, ν, h'⟩ ?_ ?_)
    · exact Or.inr (Or.inr (Or.inl (Set.mem_singleton_iff.2 (sub_add_cancel _ _))))
    · exact Or.inr (Or.inr (Or.inr (Set.mem_singleton_iff.2 (by dsimp only; abel))))
    · exact Or.inl (Set.mem_singleton _)
    · exact Or.inr (Or.inl (Set.mem_singleton _))
  · rw [norm_zero]
    linarith

/-- **At depth `0` every link meeting `Ω₀` is a retained bond of the finest level**: for the
domains truncated after `0` steps every site has layer `0`, `Λ_0` is `Ω₀` and no site is inner. -/
theorem mem_retainedBonds_truncatedDomains_zero_last_of_meets
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))) :
    l ∈ retainedBonds L N K (truncatedDomains Ω 0) (Fin.last K) := by
  have hlay : ∀ x : ι → ZMod (towerSize L N K),
      Multiscale.layer K (truncatedDomains Ω 0) x = 0 := fun x ↦ by
    unfold Multiscale.layer
    refine Nat.findGreatest_eq_zero_iff.2 fun j hj _ hx ↦ ?_
    simp [truncatedDomains, show ¬ j ≤ 0 by omega] at hx
  have hsite : ∀ x : ι → ZMod (towerSize L N K),
      x ∈ (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
        x ∈ levelSites L N K (truncatedDomains Ω 0) (Fin.last K) := fun x hx ↦ by
    refine Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨?_, ?_⟩, towerIndex_self x⟩
    · simpa [truncatedDomains] using hx
    · rw [hlay, Fin.val_last, Nat.sub_self]
  have hinner : ∀ x : ι → ZMod (towerSize L N K),
      x ∉ levelInnerSites L N K (truncatedDomains Ω 0) (Fin.last K) := fun x hx ↦ by
    obtain ⟨y, hy, -⟩ := Finset.mem_image.1 hx
    have h := (Finset.mem_filter.1 hy).2
    rw [hlay] at h
    omega
  refine mem_retainedBonds.2 ⟨?_, hinner _, hinner _⟩
  rcases hl with h | h
  · exact Or.inl (hsite _ h)
  · exact Or.inr (hsite _ h)

/-- **At depth `0` the data fix the links meeting `Ω₀`**: two fields with the same data for the
domains truncated after `0` steps agree on every link meeting `Ω₀`. -/
theorem apply_eq_of_mixedData_truncatedDomains_zero_eq
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {U U' : LevelField ι n L N K}
    (h : (fun i b ↦ mixedData (truncatedDomains Ω 0) U i b) =
      fun i b ↦ mixedData (truncatedDomains Ω 0) U' i b)
    {l : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hl : l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K)))) : U l = U' l := by
  have h1 := congrFun (congrFun h (Fin.last K))
    ⟨l, mem_retainedBonds_truncatedDomains_zero_last_of_meets hl⟩
  exact (finestAverage_self_apply U l).symm.trans (h1.trans (finestAverage_self_apply U' l))

/-- **The conclusion of the leaf with a torus configuration at depth `0`** (CMP 102b Theorem 1 at
`k = 0`, a PARTIAL PROOF of the owed lgt leaf
`exists_minimalOrbit_and_unique_criticalOrbit_of_torusConfiguration`; review RV114 A3, "by hand"
there). For every depth `K`, every sequence `Ω` and every data `Φ` of the domains truncated after
`0` steps, if `0 < ε₁`, `1 ≤ B₃`, `2(|ι| - 1) ≤ B₃` and (P2) holds — a field `W` on the torus equal
to the data on the bonds of `Λ_0` whose mixed plaquettes of the finest level are within `ε₁` of
`1` — then `U := W` is a minimal configuration of the action (5) on `Ω₀` in the space (8)
(`domainRegularSet` at `B₃ ε₁` with Bałaban's `D⋆ ∂U`) with the data `Φ`, it is critical in the
space (6) at every `ε₀ ≥ B₃ ε₁`, and every critical configuration of (6) with the data `Φ` is its
gauge transform by `u = 1` on the links meeting `Ω₀`. Neither (P1), nor a domain sequence, nor
`ε₁ ≤ a₁`, nor `ε₀ ≤ a₀` is used. -/
theorem exists_minimalOrbit_of_torusConfiguration_zero
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ε₁ B₃ : ℝ} (hε₁ : 0 < ε₁) (hB₁ : 1 ≤ B₃)
    (hB : 2 * ((Fintype.card ι : ℝ) - 1) ≤ B₃) (Φ : MixedField ι n L N K (truncatedDomains Ω 0))
    (hP2 : ∃ W : LevelField ι n L N K,
      (∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι)
          (hb : b ∈ retainedBonds L N K (truncatedDomains Ω 0) (Fin.last K)),
        W b = Φ (Fin.last K) ⟨b, hb⟩) ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        IsMixedPlaquette (truncatedDomains Ω 0) (Fin.last K) p →
          ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ < ε₁) :
    ∃ U : LevelField ι n L N K,
      IsMinimalConfiguration (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω 0))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ B₃ * ε₁) (fun _ ↦ B₃ * ε₁) (truncatedDomains Ω 0) 0
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U ∧
      ∀ ε₀ : ℝ, B₃ * ε₁ ≤ ε₀ →
        IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
          (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
          (mixedData (truncatedDomains Ω 0))
          ((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
            (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω 0) 0
            (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U ∧
        ∀ U' : LevelField ι n L N K,
          IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
            (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
            (mixedData (truncatedDomains Ω 0))
            ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
              (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω 0) 0
              (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U' →
          ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
            (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω 0) i,
              u (towerLift L N K i z) = 1) ∧
            ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
              l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
              U' l =
                gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l := by
  obtain ⟨W, hWd, hWp⟩ := hP2
  have hdata : (fun i b ↦ mixedData (truncatedDomains Ω 0) W i b) = Φ :=
    mixedData_truncatedDomains_zero_eq_of_forall_apply_eq hWd
  have hfix : ∀ U' : LevelField ι n L N K,
      (fun i b ↦ mixedData (truncatedDomains Ω 0) U' i b) = Φ →
      ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
        l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) → U' l = W l :=
    fun U' hU' l hl ↦ apply_eq_of_mixedData_truncatedDomains_zero_eq (hU'.trans hdata.symm) hl
  have hS : ∀ U' : LevelField ι n L N K,
      (fun i b ↦ mixedData (truncatedDomains Ω 0) U' i b) = Φ →
      domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))) U' =
        domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))) W := fun U' hU' ↦
    domainWilsonAction_congr _ fun l hl ↦ hfix U' hU' l (domainLinks_subset_setOf_meets hl)
  obtain ⟨δ, hδ0, hδ, hle⟩ : ∃ δ : ℝ, 0 ≤ δ ∧ δ < ε₁ ∧
      ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        IsMixedPlaquette (truncatedDomains Ω 0) (Fin.last K) p →
          ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
            Matrix n n ℂ) - 1‖ ≤ δ := by
    classical
    by_cases hs : (Finset.univ.filter fun p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι ↦
        IsMixedPlaquette (truncatedDomains Ω 0) (Fin.last K) p).Nonempty
    · obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image _ (fun p ↦
        ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
          Matrix n n ℂ) - 1‖) hs
      exact ⟨_, le_max_left 0 _, max_lt hε₁ (hWp a (Finset.mem_filter.1 ha).2),
        fun p hp ↦ le_max_of_le_right (hmax p (Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩))⟩
    · exact ⟨0, le_rfl, hε₁, fun p hp ↦
        absurd ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ p, hp⟩⟩ hs⟩
  have hmap : ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
      plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p =
        Matrix.specialUnitaryGroup.toUnitary (plaquetteHolonomy (Pi.single · 1) W p) := fun p ↦ by
    simp only [toUnitaryLevelField, plaquetteHolonomy, squareHolonomy, map_mul, map_inv]
  have hmem : ∀ c : ℝ, B₃ * ε₁ ≤ c → toUnitaryLevelField W ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ c) (fun _ ↦ c)
      (truncatedDomains Ω 0) 0 (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
    intro c hc
    refine mem_domainRegularSet_zero_of_torusConfiguration hWp
      (S := plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) (ε := fun _ ↦ c)
      (εl := fun _ ↦ c) ((le_mul_of_one_le_left hε₁.le hB₁).trans hc) fun l hl ↦ ?_
    have hD := norm_plaquetteDivergence_le_card_sub_one_of_meets (Pi.single · 1) hδ0
      (toUnitaryLevelField W) l fun p h₁ h₂ ↦ by
        have hpΩ : p.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
          rcases hl with h | h
          · exact h₁.mono (Set.singleton_subset_iff.2 h)
          · exact h₂.mono (Set.singleton_subset_iff.2 h)
        rw [hmap, Matrix.specialUnitaryGroup.coe_toUnitary]
        exact hle p (isMixedPlaquette_truncatedDomains_zero_last hpΩ)
    calc ‖plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1 (toUnitaryLevelField W) l‖
        ≤ ((Fintype.card ι : ℝ) - 1) * (2 * δ) := hD
      _ = (2 * ((Fintype.card ι : ℝ) - 1)) * δ := by ring
      _ ≤ B₃ * δ := mul_le_mul_of_nonneg_right hB hδ0
      _ < B₃ * ε₁ := mul_lt_mul_of_pos_left hδ (by linarith)
      _ ≤ c := hc
  refine ⟨W, ⟨hmem _ le_rfl, hdata, fun U' _ hU' ↦ (hS U' hU').ge⟩, fun ε₀ hε₀ ↦
    ⟨⟨hmem ε₀ hε₀, hdata, fun γ _ hev _ ↦ ?_⟩, fun U' hU' ↦ ⟨1, fun _ _ _ _ ↦ rfl, fun l hl ↦ ?_⟩⟩⟩
  · exact (hasDerivAt_const (0 : ℝ) (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K)))
      W)).congr_of_eventuallyEq (hev.mono fun t ht ↦ hS (γ t) ht.2)
  · rw [gaugeTransform_one]
    exact hfix U' hU'.2.1 l hl

/-- **The leaf with a torus configuration at `k = 0`, in its own text** (a PARTIAL PROOF of the owed
lgt leaf `exists_minimalOrbit_and_unique_criticalOrbit_of_torusConfiguration`: its statement with
`∀ k ≤ K` replaced by `k = 0`, token for token otherwise). The constants are `M₁₀ = 1`, `R₁ = 0`,
`a₁ = 1` and `B₃ = a₀ = max(1, 2(|ι| - 1))`; the premise (P1) and the domain sequence are not used
(`exists_minimalOrbit_of_torusConfiguration_zero`). -/
theorem exists_minimalOrbit_and_unique_criticalOrbit_of_torusConfiguration_zero (ι n : Type*)
    [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] (L : ℕ) [NeZero L] :
    ∃ M₁₀ : ℕ, ∀ m₁ : ℕ, M₁₀ ≤ L ^ m₁ →
    ∃ R₁ : ℕ, ∃ a₀ a₁ B₃ : ℝ, 0 < a₀ ∧ 0 < a₁ ∧ 0 < B₃ ∧ B₃ * a₁ ≤ a₀ ∧
      ∀ (N : ℕ) [NeZero N] (K r : ℕ), R₁ ≤ L ^ r →
      ∀ Ω : ℕ → Finset (ι → ZMod (towerSize L N K)),
        IsDomainSequence L N K (L ^ m₁) ((L ^ r * L ^ m₁ : ℕ) : ℝ) Ω →
      ∀ ε₁ : ℝ, 0 < ε₁ → ε₁ ≤ a₁ →
      ∀ Φ : MixedField ι n L N K (truncatedDomains Ω 0),
        MixedCurvatureSmallOnDefinedOf (truncatedDomains Ω 0) ε₁ Φ
          (fun j (U : LevelField ι n L N (j + 1)) ↦
            torusSpecialUnitaryBlockAverageMap L (towerSize L N j) U) →
        (∃ W : LevelField ι n L N K,
          (∀ (b : LatticeLink (ι → ZMod (towerSize L N K)) ι)
              (hb : b ∈ retainedBonds L N K (truncatedDomains Ω 0) (Fin.last K)),
            W b = Φ (Fin.last K) ⟨b, hb⟩) ∧
          ∀ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
            IsMixedPlaquette (truncatedDomains Ω 0) (Fin.last K) p →
              ‖((plaquetteHolonomy (Pi.single · 1) W p : Matrix.specialUnitaryGroup n ℂ) :
                Matrix n n ℂ) - 1‖ < ε₁) →
        ∃ U : LevelField ι n L N K,
          IsMinimalConfiguration (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
            (mixedData (truncatedDomains Ω 0))
            ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
              (fun _ ↦ B₃ * ε₁) (fun _ ↦ B₃ * ε₁) (truncatedDomains Ω 0) 0
              (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U ∧
          ∀ ε₀ : ℝ, B₃ * ε₁ ≤ ε₀ → ε₀ ≤ a₀ →
            IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
              (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
              (mixedData (truncatedDomains Ω 0))
              ((domainRegularSet (Pi.single · 1)
                (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
                (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω 0) 0
                (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U ∧
            ∀ U' : LevelField ι n L N K,
              IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
                (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
                (mixedData (truncatedDomains Ω 0))
                ((domainRegularSet (Pi.single · 1)
                  (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
                  (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω 0) 0
                  (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U' →
              ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
                (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω 0) i,
                  u (towerLift L N K i z) = 1) ∧
                ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
                  l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
                  U' l =
                    gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l := by
  have hB : (0 : ℝ) < max 1 (2 * ((Fintype.card ι : ℝ) - 1)) :=
    lt_of_lt_of_le one_pos (le_max_left _ _)
  refine ⟨1, fun m₁ _ ↦ ⟨0, max 1 (2 * ((Fintype.card ι : ℝ) - 1)), 1,
    max 1 (2 * ((Fintype.card ι : ℝ) - 1)), hB, one_pos, hB, (mul_one _).le, ?_⟩⟩
  intro N _ K r _ Ω _ ε₁ hε₁ _ Φ _ hP2
  obtain ⟨U, h1, h2⟩ := exists_minimalOrbit_of_torusConfiguration_zero hε₁ (le_max_left _ _)
    (le_max_right _ _) Φ hP2
  exact ⟨U, h1, fun ε₀ h₀ _ ↦ h2 ε₀ h₀⟩
/-- **CMP 102b Theorem 1 at the depth `0`, from (7), at constants chosen beforehand** (T. Bałaban,
CMP 102 (1985) 277–309: Theorem 1, p. 279, at `k = 0`; (7), p. 278; the spaces (6) and (8),
p. 279; the base of the induction (11)–(14), p. 280). For every depth `K`, every sequence `Ω`,
every `ε₁ > 0` and every `B₃` with `1 ≤ B₃` and `2(|ι| - 1) ≤ B₃`, given BEFORE the data: data `Φ`
of the domains truncated after `0` steps whose mixed curvature (7) is below `ε₁`
(`MixedCurvatureSmall`) have a minimal configuration `U` of the action (5) on `Ω₀` in the space
(8) (`domainRegularSet` at `B₃ ε₁`) with the data `Φ`; `U` is critical in the space (6) at EVERY
`ε₀ ≥ B₃ ε₁`, and every critical configuration of (6) at such an `ε₀` with the data `Φ` is the
gauge transform of `U` by `u = 1` on the links meeting `Ω₀`, with `u = 1` at every iterated block
centre. No constant is chosen here: the conclusion holds at the `B₃` that an induction over the
depth fixes once (for example `B₃ ≥ max(1, 4|ι|)`). -/
theorem exists_minimalOrbit_and_unique_criticalOrbit_zero
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {ε₁ B₃ : ℝ} (hε₁ : 0 < ε₁) (hB₁ : 1 ≤ B₃)
    (hB : 2 * ((Fintype.card ι : ℝ) - 1) ≤ B₃) (Φ : MixedField ι n L N K (truncatedDomains Ω 0))
    (hΦ : MixedCurvatureSmall (truncatedDomains Ω 0) ε₁ Φ) :
    ∃ U : LevelField ι n L N K,
      IsMinimalConfiguration (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
        (mixedData (truncatedDomains Ω 0))
        ((domainRegularSet (Pi.single · 1)
          (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
          (fun _ ↦ B₃ * ε₁) (fun _ ↦ B₃ * ε₁) (truncatedDomains Ω 0) 0
          (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U ∧
      ∀ ε₀ : ℝ, B₃ * ε₁ ≤ ε₀ →
        IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
          (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
          (mixedData (truncatedDomains Ω 0))
          ((domainRegularSet (Pi.single · 1)
            (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
            (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω 0) 0
            (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U ∧
        ∀ U' : LevelField ι n L N K,
          IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
            (domainWilsonAction (Ω 0 : Set (ι → ZMod (towerSize L N K))))
            (mixedData (truncatedDomains Ω 0))
            ((domainRegularSet (Pi.single · 1)
              (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L
              (fun _ ↦ ε₀) (fun _ ↦ ε₀) (truncatedDomains Ω 0) 0
              (Ω 0 : Set (ι → ZMod (towerSize L N K)))).preimage toUnitaryLevelField) Φ U' →
          ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
            (∀ i ≤ K, ∀ z ∈ levelSites L N K (truncatedDomains Ω 0) i,
              u (towerLift L N K i z) = 1) ∧
            ∀ l : LatticeLink (ι → ZMod (towerSize L N K)) ι,
              l.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) →
              U' l =
                gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l :=
  exists_minimalOrbit_of_torusConfiguration_zero hε₁ hB₁ hB Φ hΦ.exists_torusConfiguration

end LatticeGauge.LargeField

/-- info:
'LatticeGauge.LargeField.exists_minimalOrbit_and_unique_criticalOrbit_zero'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.exists_minimalOrbit_and_unique_criticalOrbit_zero
