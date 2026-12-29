/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalRestriction
public import GibbsMeasure.Model.LatticeGauge.LargeField.MinimalOrbitBackground
public import GibbsMeasure.Model.LatticeGauge.LargeField.FlatOperatorsLayerTransport
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerRealMinimiserOf
public import GibbsMeasure.Model.LatticeGauge.DomainSequencePatch

/-!
# Criticality in the fibre of a torus-rooted sub-tower

T. Bałaban, CMP 102 (1985) 277, §F, (145)–(151): a critical field of the large-field problem on
`Ω₀`, gauge transformed and cut to a sub-tower `C ⊆ Ω` of a cube, is critical for the action on
the whole torus over the data of the torus-rooted tower `Ĉ` (`Ĉ₀` the torus, `Ĉ_n = C_n`).

* `IsDomainSequence.isSeparatedTower`: a domain sequence is separated in the sup distance;
* `domainWilsonAction_univ_add_eq_of_eqOn_retainedBonds_last`: off `C₀` the action reads only
  rows of the finest level of `Ĉ`;
* `isCriticalConfiguration_ite_zero_univ_of_mem_reducedCriticalSet`: from the reduced rows of `C`
  to the rows of `Ĉ`;
* `isCriticalConfiguration_ite_zero_univ_of_isCriticalConfiguration`: the assembly from the
  critical field of an open regular class.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K M : ℕ} [NeZero L] [NeZero N] {ϱ : ℝ}
  {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

/-- **A domain sequence is a separated tower** in the sup distance: blocks of side `M L^t` with
`M ∣ N`, and a graph separation `ϱ ≥ |ι| (R₁ M + 2)` gives `R₁ M L^t + 1 <` the sup distance
(the graph distance is at most `|ι|` times the sup distance). -/
theorem IsDomainSequence.isSeparatedTower (hΩ : IsDomainSequence L N K M ϱ Ω) (hMN : M ∣ N)
    {R₁ : ℕ} (hϱ : (Fintype.card ι : ℝ) * (R₁ * M + 2) ≤ ϱ) :
    LargeField.IsSeparatedTower ι (towerSize L N K) L M R₁ 0 K Ω := by
  refine ⟨fun t ht ↦ hΩ.antitone t ht, fun t ht ↦ ⟨fun x hx y hxy ↦ ?_, fun hd ↦ ?_⟩,
    fun t ht x hx z hz ↦ ?_⟩
  · simp only [zero_add] at hxy
    exact hΩ.cubes t ht x y (fun μ ↦ (hxy μ).symm) hx
  · refine absurd ?_ hd
    rw [zero_add, towerSize_eq, mul_comm (L ^ K) N]
    exact Nat.mul_dvd_mul hMN (pow_dvd_pow L ht)
  · have hsep := hΩ.separated t ht z hz x hx
    have hdist : (SimpleGraph.cubeWallGraph ι (ZMod (towerSize L N K))).dist z x ≤
        Fintype.card ι * ZMod.torusSupDist x z := by
      rw [← Multiscale.torusNatDist_eq_dist, ZMod.torusSupDist_comm]
      calc Multiscale.torusNatDist z x = ∑ ν, (z ν - x ν).valMinAbs.natAbs := rfl
        _ ≤ ∑ _ν : ι, ZMod.torusSupDist z x :=
          Finset.sum_le_sum fun ν _ ↦ ZMod.natAbs_valMinAbs_le_torusSupDist z x ν
        _ = Fintype.card ι * ZMod.torusSupDist z x := by simp
    have hdist' : ((SimpleGraph.cubeWallGraph ι (ZMod (towerSize L N K))).dist z x : ℝ) ≤
        Fintype.card ι * (ZMod.torusSupDist x z : ℝ) := by exact_mod_cast hdist
    have hc : (0 : ℝ) ≤ Fintype.card ι := Nat.cast_nonneg _
    have hP : (1 : ℝ) ≤ (L : ℝ) ^ t :=
      one_le_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne L))
    have h1 : (Fintype.card ι : ℝ) * ((R₁ * M + 2) * (L : ℝ) ^ t) ≤ ϱ * (L : ℝ) ^ t := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hϱ (by positivity)
    have h3 := lt_of_mul_lt_mul_left (h1.trans_lt (hsep.trans_le hdist')) hc
    have h4 : ((R₁ * M * L ^ t + 1 : ℕ) : ℝ) < (ZMod.torusSupDist x z : ℝ) := by
      push_cast
      linarith
    rw [zero_add]
    exact_mod_cast h4

namespace LargeField

/-- **The corners of a plaquette leaving `Ω'₀` have layer `0`** for a separated `Ω'` with
`L ≤ R₁ 𝔐`: they lie within sup distance `2` of a site outside `Ω'₀`. -/
theorem layer_eq_zero_of_mem_corners_of_not_subset {𝔐 R₁ : ℕ}
    {Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    {p : LatticePlaquette (BareSite ι L N K) ι}
    (hp : ¬ p.corners (Pi.single · 1) ⊆ (↑(Ω' 0) : Set (BareSite ι L N K)))
    {x : BareSite ι L N K} (hx : x ∈ p.corners (Pi.single · 1)) :
    Multiscale.layer K Ω' x = 0 := by
  obtain ⟨z, hzc, hz⟩ := Set.not_subset.1 hp
  by_contra h0
  have hlK := Multiscale.layer_le K Ω' x
  have hx1 : x ∈ Ω' (0 + 1) :=
    Multiscale.mem_of_le_layer (fun j _ hj ↦ hΩ'.1 j hj) (by omega) (by omega)
  have hsep := hΩ'.2.2 0 (by omega) x hx1 z hz
  have hd := torusSupDist_le_two_of_mem_corners hx hzc
  simp only [Nat.add_zero, pow_zero, mul_one] at hsep
  have hL : 1 ≤ L := Nat.one_le_iff_ne_zero.2 (NeZero.ne L)
  omega

/-- **The links of a plaquette leaving `Ω'₀` are rows of the finest level of the torus-rooted
tower** (the frozen collar of CMP 102b §F): their end points are corners of layer `0`, outside
`Ω'₁` (`mem_retainedBonds_last_ite_zero_univ_iff`). -/
theorem mem_retainedBonds_last_ite_zero_univ_of_mem_links {M' 𝔐 R₁ : ℕ} {ϱ' : ℝ}
    {Ω' : ℕ → Finset (BareSite ι L N K)} (hD : IsDomainSequence L N K M' ϱ' Ω') (hK : 1 ≤ K)
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    {p : LatticePlaquette (BareSite ι L N K) ι}
    (hp : ¬ p.corners (Pi.single · 1) ⊆ (↑(Ω' 0) : Set (BareSite ι L N K)))
    {l : LatticeLink (BareSite ι L N K) ι} (hl : l ∈ p.links (Pi.single · 1)) :
    l ∈ retainedBonds L N K (fun m ↦ if m = 0 then univ else Ω' m) (Fin.last K) := by
  obtain ⟨hc₁, hc₂⟩ := endpoints_mem_of_mem_domainLinks (Ξ := p.corners (Pi.single · 1))
    ⟨p, subset_rfl, hl⟩
  have hout (x : BareSite ι L N K) (hx : x ∈ p.corners (Pi.single · 1)) : x ∉ Ω' 1 :=
    Multiscale.not_mem_of_layer_lt
      (by rw [layer_eq_zero_of_mem_corners_of_not_subset hΩ' hR hp hx]; exact Nat.one_pos) hK
  exact (mem_retainedBonds_last_ite_zero_univ_iff hD hK l).2 ⟨hout _ hc₁, hout _ hc₂⟩

/-- **Off `Ω'₀` the action on the torus reads only frozen links** (CMP 102b §F; the second
equality of the action identity of the unit extension): for a field `W` equal to `U` on the rows
of the finest level of the torus-rooted tower, `S_T(W) + S_{Ω'₀}(U) = S_{Ω'₀}(W) + S_T(U)`
(`mem_retainedBonds_last_ite_zero_univ_of_mem_links`). -/
theorem domainWilsonAction_univ_add_eq_of_eqOn_retainedBonds_last {n : Type*} [Fintype n]
    [DecidableEq n] {M' 𝔐 R₁ : ℕ} {ϱ' : ℝ} {Ω' : ℕ → Finset (BareSite ι L N K)}
    (hD : IsDomainSequence L N K M' ϱ' Ω') (hK : 1 ≤ K)
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    {U W : LevelField ι n L N K}
    (hW : ∀ b ∈ retainedBonds L N K (fun m ↦ if m = 0 then univ else Ω' m) (Fin.last K),
      W b = U b) :
    domainWilsonAction (Set.univ : Set (BareSite ι L N K)) W +
        domainWilsonAction (↑(Ω' 0) : Set (BareSite ι L N K)) U =
      domainWilsonAction (↑(Ω' 0) : Set (BareSite ι L N K)) W +
        domainWilsonAction (Set.univ : Set (BareSite ι L N K)) U := by
  unfold domainWilsonAction
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  by_cases h : p.corners (Pi.single · 1) ⊆ (↑(Ω' 0) : Set (BareSite ι L N K))
  · simp only [h, Set.subset_univ, ↓reduceIte]
  · have e : plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField W) p =
        plaquetteHolonomy (Pi.single · 1) (toUnitaryLevelField U) p :=
      plaquetteHolonomy_congr_of_links fun l hl ↦ by
        simp only [toUnitaryLevelField, hW l
          (mem_retainedBonds_last_ite_zero_univ_of_mem_links hD hK hΩ' hR h hl)]
    simp only [h, Set.subset_univ, ↓reduceIte, e, add_zero, zero_add]

/-- **From the reduced rows of a sub-tower to the rows of its torus-rooted tower** (CMP 102b §F,
(145)–(151); the action identity of the unit extension): let `Ω'` be a domain sequence, separated
with `L ≤ R₁ 𝔐`, `K ≥ 1`. A field critical for the action on `Ω'₀` over its reduced rows is
critical for the action on the torus over the data of the torus-rooted tower, in `Set.univ`: the
rows of `Ω'` are rows of that tower (`retainedBonds_subset_ite_zero_univ`), and off `Ω'₀` the
action reads only its frozen finest rows
(`domainWilsonAction_univ_add_eq_of_eqOn_retainedBonds_last`). -/
theorem isCriticalConfiguration_ite_zero_univ_of_mem_reducedCriticalSet {n : Type*} [Fintype n]
    [DecidableEq n] {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}
    {M' 𝔐 R₁ : ℕ} {ϱ' : ℝ} {Ω' : ℕ → Finset (BareSite ι L N K)}
    (hD : IsDomainSequence L N K M' ϱ' Ω') (hK : 1 ≤ K)
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    {U : LevelField ι n L N K}
    (hU : U ∈ reducedCriticalSet L N K Ω' A (fun i b ↦ finestAverage L N i U b.1 A)) :
    IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
      (domainWilsonAction (Set.univ : Set (BareSite ι L N K)))
      (fun (W : LevelField ι n L N K) (i : Fin (K + 1))
        (b : ↥(retainedBonds L N K (fun m ↦ if m = 0 then univ else Ω' m) i)) ↦
          mixedData (fun m ↦ if m = 0 then univ else Ω' m) W i b A) Set.univ
      (fun (i : Fin (K + 1))
        (b : ↥(retainedBonds L N K (fun m ↦ if m = 0 then univ else Ω' m) i)) ↦
          mixedData (fun m ↦ if m = 0 then univ else Ω' m) U i b A) U := by
  obtain ⟨-, -, hcrit⟩ := hU
  refine ⟨Set.mem_univ _, rfl, fun γ hγ hev hd ↦ ?_⟩
  have hfib : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Set.univ ∧
      (fun (i : Fin (K + 1)) (b : ↥(reducedRows L N K Ω' i)) ↦
        finestAverage L N i (γ t) b.1 A) =
        fun (i : Fin (K + 1)) (b : ↥(reducedRows L N K Ω' i)) ↦
          finestAverage L N i U b.1 A := by
    filter_upwards [hev] with t ht
    refine ⟨Set.mem_univ _, funext fun i ↦ funext fun b ↦ ?_⟩
    exact congrFun (congrFun ht.2 i) ⟨b.1, retainedBonds_subset_ite_zero_univ hD i
      (reducedRows_subset_retainedBonds Ω' i b.2)⟩
  have key := hcrit γ hγ hfib hd
  have hS : (fun t ↦ domainWilsonAction (Set.univ : Set (BareSite ι L N K)) (γ t)) =ᶠ[𝓝 0]
      fun t ↦ domainWilsonAction (↑(Ω' 0) : Set (BareSite ι L N K)) (γ t) +
        (domainWilsonAction (Set.univ : Set (BareSite ι L N K)) U -
          domainWilsonAction (↑(Ω' 0) : Set (BareSite ι L N K)) U) := by
    filter_upwards [hev] with t ht
    have h := domainWilsonAction_univ_add_eq_of_eqOn_retainedBonds_last hD hK hΩ' hR
      (W := γ t) (U := U) fun b hb ↦ by
        have h : finestAverage L N K (γ t) b A = finestAverage L N K U b A :=
          congrFun (congrFun ht.2 (Fin.last K)) ⟨b, hb⟩
        rwa [finestAverage_self_apply_of_map, finestAverage_self_apply_of_map] at h
    linarith
  exact (key.add_const _).congr_of_eventuallyEq hS

/-- **A critical field of an open regular class, gauge transformed and cut to a separated
sub-sequence, is critical over the reduced rows of the sub-sequence** (CMP 102b §F, at the
double-contour average (0.4)): the strict class is open
(`isCriticalConfiguration_iff_of_mem_domainRegularSet`), criticality is gauge covariant
(`gaugeTransform_mem_rowCriticalSet`), and it restricts to `Ω' ⊆ Ω`
(`mem_rowCriticalSet_of_eqOn_innerBonds`; a retained row of `Ω` has no end point in `Ω'_{q+1}`). -/
theorem mem_reducedCriticalSet_of_isCriticalConfiguration_of_eqOn_innerBonds {n : Type*}
    [Fintype n] [DecidableEq n] {𝔐 R₁ : ℕ} {Ω Ω' : ℕ → Finset (BareSite ι L N K)}
    (hΩ' : IsSeparatedTower ι (towerSize L N K) L 𝔐 R₁ 0 K Ω') (hR : L ≤ R₁ * 𝔐)
    (hsub : ∀ j ≤ K, Ω' j ⊆ Ω j) {ε εl : ℕ → ℝ} {Ωr : ℕ → Finset (BareSite ι L N K)} {m : ℕ}
    {Y : Set (BareSite ι L N K)} {Φ : MixedField ι n L N K Ω} {U : LevelField ι n L N K}
    (hU : IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
      (domainWilsonAction (↑(Ω 0) : Set (BareSite ι L N K))) (mixedData Ω)
      ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L ε εl Ωr m Y).preimage
          toUnitaryLevelField) Φ U)
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) {U₁ : LevelField ι n L N K}
    (hU₁ : ∀ l ∈ innerBonds (Pi.single · 1) (Ω' 0),
      U₁ l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l) :
    U₁ ∈ reducedCriticalSet L N K Ω' (fun j (V : LevelField ι n L N (j + 1)) ↦
        torusSpecialUnitaryBlockAverageMap L (towerSize L N j) V)
      (fun i b ↦ finestAverage L N i U₁ b.1) := by
  have hU' := (isCriticalConfiguration_iff_of_mem_domainRegularSet
    (continuous_plaquetteDivergence _ 1) hU.1).1 hU
  have hg := gaugeTransform_mem_rowCriticalSet (R := retainedBonds L N K Ω)
    (A := fun j (V : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) V)
    (fun _ u' V ↦ torusSpecialUnitaryBlockAverageMap_gaugeTransform u' V) u hU'
  exact mem_rowCriticalSet_of_eqOn_innerBonds (R := retainedBonds L N K Ω)
    (R' := reducedRows L N K Ω')
    (fun j c V V' h ↦ torusSpecialUnitaryBlockAverageMap_apply_congr_of_twoBlock j c V V' h)
    hΩ' hR hsub
    (fun _ c hc ↦ Or.inr ⟨fun h ↦ (mem_retainedBonds.1 hc).2.1
        (levelInnerSites_subset_of_subset hsub _ h),
      fun h ↦ (mem_retainedBonds.1 hc).2.2 (levelInnerSites_subset_of_subset hsub _ h)⟩)
    (fun _ ↦ subset_rfl)
    (fun i _ hc l g₁ g₂ ↦ mem_innerBonds_of_mem_fullRows hΩ' hR
      (reducedRows_subset_fullRows Ω' i hc) l g₁ g₂) hg hU₁

/-- **Criticality of the gauge-transformed cut in the fibre of the torus-rooted tower** (CMP 102b
§F, (145)–(151), at the double-contour average (0.4)): let `U` be critical for the action on `Ω₀`
in an open regular class of `Ω` with the data `Φ`, `C ⊆ Ω` a domain sequence with blocks of side
`M' ∣ N` and separation `ϱ' ≥ |ι| (L M' + 2)`, `K ≥ 1`, `u` a gauge and `U₁` equal to `u · U` on the
inner bonds of `C₀`. Then `U₁` is critical for the action on the torus over the data of the
torus-rooted tower `Ĉ` (`Ĉ₀` the torus, `Ĉ_m = C_m`), in every class `R ∋ U₁`. -/
theorem isCriticalConfiguration_ite_zero_univ_of_isCriticalConfiguration {n : Type*} [Fintype n]
    [DecidableEq n] {M' : ℕ} {ϱ' : ℝ} {Ω C : ℕ → Finset (BareSite ι L N K)}
    (hC : IsDomainSequence L N K M' ϱ' C) (hMN : M' ∣ N)
    (hϱ : (Fintype.card ι : ℝ) * (L * M' + 2) ≤ ϱ') (hK : 1 ≤ K) (hsub : ∀ j ≤ K, C j ⊆ Ω j)
    {ε εl : ℕ → ℝ} {Ωr : ℕ → Finset (BareSite ι L N K)} {m : ℕ} {Y : Set (BareSite ι L N K)}
    {Φ : MixedField ι n L N K Ω} {U : LevelField ι n L N K}
    (hU : IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
      (domainWilsonAction (↑(Ω 0) : Set (BareSite ι L N K))) (mixedData Ω)
      ((domainRegularSet (Pi.single · 1)
        (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L ε εl Ωr m Y).preimage
          toUnitaryLevelField) Φ U)
    (u : BareSite ι L N K → Matrix.specialUnitaryGroup n ℂ) {U₁ : LevelField ι n L N K}
    (hU₁ : ∀ l ∈ innerBonds (Pi.single · 1) (C 0),
      U₁ l = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U l)
    {R : Set (LevelField ι n L N K)} (hU₁R : U₁ ∈ R) :
    IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
      (domainWilsonAction (Set.univ : Set (BareSite ι L N K)))
      (mixedData (fun j ↦ if j = 0 then univ else C j)) R
      (mixedData (fun j ↦ if j = 0 then univ else C j) U₁) U₁ := by
  have hsep := hC.isSeparatedTower hMN (R₁ := L) hϱ
  have hR : L ≤ L * M' := Nat.le_mul_of_pos_right L (Nat.pos_of_dvd_of_pos hMN (NeZero.pos N))
  have h := isCriticalConfiguration_ite_zero_univ_of_mem_reducedCriticalSet hC hK hsep hR
    (mem_reducedCriticalSet_of_isCriticalConfiguration_of_eqOn_innerBonds hsep hR hsub hU u hU₁)
  exact ⟨hU₁R, h.2.1, fun γ hγ hev hd ↦
    h.2.2 γ hγ (hev.mono fun _ ht ↦ ⟨Set.mem_univ _, ht.2⟩) hd⟩

/-- **Joint witness of `isCriticalConfiguration_ite_zero_univ_of_isCriticalConfiguration`**: all
its premises together on the whole-torus tower (`Ω = C = T`, blocks of side `1`, separation
`|ι| (L + 2)`), at `K ≥ 1`, the flat field `U = U₁ = 1` (minimal, hence critical, in the class of
the torus at a positive threshold), the trivial gauge and `R = Set.univ`.
Exercises: (i) PREMISE SATISFIABILITY only. -/
theorem isCriticalConfiguration_ite_zero_univ_of_isCriticalConfiguration_univ {n : Type*}
    [Fintype n] [DecidableEq n] [Nonempty n] (hK : 1 ≤ K) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    IsCriticalConfiguration (fun (W : LevelField ι n L N K) l ↦ (W l : Matrix n n ℂ))
      (domainWilsonAction (Set.univ : Set (BareSite ι L N K)))
      (mixedData (fun j ↦ if j = 0 then univ else (univ : Finset (BareSite ι L N K)))) Set.univ
      (mixedData (fun j ↦ if j = 0 then univ else (univ : Finset (BareSite ι L N K))) 1) 1 := by
  have hD : IsDomainSequence L N K 1 ((Fintype.card ι : ℝ) * (L * (1 : ℕ) + 2))
      (fun _ ↦ (univ : Finset (BareSite ι L N K))) :=
    ⟨fun _ _ ↦ subset_rfl, fun _ _ _ y _ _ ↦ mem_univ y, fun _ _ x hx ↦ absurd (mem_univ x) hx⟩
  have hmem : toUnitaryLevelField (1 : LevelField ι n L N K) ∈ domainRegularSet (Pi.single · 1)
      (plaquetteDivergence (A := Matrix n n ℂ) (Pi.single · 1) 1) L (fun _ ↦ ε₀) (fun _ ↦ ε₀)
      (fun _ ↦ (univ : Finset (BareSite ι L N K))) K Set.univ := by
    rw [toUnitaryLevelField_one]
    exact one_mem_domainRegularSet _ (plaquetteDivergence_one _ 1) (NeZero.pos L) _ _ _
      (fun _ _ ↦ hε₀) (fun _ _ ↦ hε₀)
  have h1 := one_mem_rowCriticalSet (fun _ ↦ (univ : Finset (BareSite ι L N K)))
    (retainedBonds L N K (fun _ ↦ univ)) (fun j (V : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) V)
  have hU := (isCriticalConfiguration_iff_of_mem_domainRegularSet
    (continuous_plaquetteDivergence _ 1) hmem
    (M := mixedData (fun _ ↦ (univ : Finset (BareSite ι L N K))))
    (V := mixedData (fun _ ↦ (univ : Finset (BareSite ι L N K))) 1)).2 h1
  exact isCriticalConfiguration_ite_zero_univ_of_isCriticalConfiguration hD (one_dvd N) le_rfl hK
    (fun _ _ ↦ subset_rfl) hU (fun _ ↦ 1) (fun l _ ↦ by simp) (Set.mem_univ _)

end LargeField

end LatticeGauge

/-- info:
'LatticeGauge.IsDomainSequence.isSeparatedTower'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.IsDomainSequence.isSeparatedTower

/-- info:
'LatticeGauge.LargeField.layer_eq_zero_of_mem_corners_of_not_subset'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.layer_eq_zero_of_mem_corners_of_not_subset

/-- info:
'LatticeGauge.LargeField.mem_retainedBonds_last_ite_zero_univ_of_mem_links'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.mem_retainedBonds_last_ite_zero_univ_of_mem_links

/-- info:
'LatticeGauge.LargeField.domainWilsonAction_univ_add_eq_of_eqOn_retainedBonds_last'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.domainWilsonAction_univ_add_eq_of_eqOn_retainedBonds_last

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_ite_zero_univ_of_mem_reducedCriticalSet'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isCriticalConfiguration_ite_zero_univ_of_mem_reducedCriticalSet

/-- info:
'LatticeGauge.LargeField.mem_reducedCriticalSet_of_isCriticalConfiguration_of_eqOn_innerBonds'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.mem_reducedCriticalSet_of_isCriticalConfiguration_of_eqOn_innerBonds

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_ite_zero_univ_of_isCriticalConfiguration'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isCriticalConfiguration_ite_zero_univ_of_isCriticalConfiguration

/-- info:
'LatticeGauge.LargeField.isCriticalConfiguration_ite_zero_univ_of_isCriticalConfiguration_univ'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms
  LatticeGauge.LargeField.isCriticalConfiguration_ite_zero_univ_of_isCriticalConfiguration_univ
