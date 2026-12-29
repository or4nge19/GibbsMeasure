/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassMixedCurvature
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedDataContinuity
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainAction
public import GibbsMeasure.Model.LatticeGauge.LargeField.AxialContinuationDomainSequence
public import GibbsMeasure.Model.LatticeGauge.LargeField.MixedCurvatureOnDefinedOf

/-!
# (7) on the plaquettes where the print defines `(∂V)(p′)`; the outer boundary of `Ω₀`

T. Bałaban, CMP 102 (1985), 277–309; (7) on p. 278 (Introduction): `|(∂V)(p′) - 1| < ε₁` for
`p′ ∈ 𝔅_k`,
with its explanation: on a plaquette `p′` of `Λ_j` whose four bonds belong to `Λ_j`,
`(∂V)(p′) = V(∂p′)`; a bond of `p′` not in `Λ_j` has its end points in `Λ_{j-1}` and carries the
average `V̄_b` of the data there. At `j = 0` there is no `Λ_{-1}` and the data `V` are given on
`𝔅_k` only: on a plaquette of `Λ_0` with a bond outside `Λ_0` (a bond with no end point in `Ω₀`,
on the outer boundary of `Ω₀`) the print defines nothing. The carrier's `MixedCurvatureSmallOf`
reads `1` on such a bond (`mixedLinkOf_last_of_notMem`).

* `MixedCurvatureSmallOnDefinedOf` (with the next implication in the light module
  `MixedCurvatureOnDefinedOf`, imported here): (7) on every plaquette of `Λ_j`, `j ≥ 1`, and on the
  plaquettes of `Λ_0` whose four bonds belong to `Λ_0` (`retainedBonds` at the finest level): the
  plaquettes where the print defines `(∂V)(p′)`. A READING of (7) at `j = 0`; it asks (7) on the
  plaquettes `p′ ⊂ Ω₀` of the action (5) and also on those with three, or two opposite, corners in
  `Ω₀`, whose four bonds are data.
* `MixedCurvatureSmallOf.mixedCurvatureSmallOnDefinedOf`: the full condition implies it;
  `mixedCurvatureSmallOnDefinedOf_iff_of_eq_univ`: the two agree when `Ω₀` is the torus.
* The finest level: `mixedLinkOf_mixedData_last_of_mem`, `mixedLinkOf_last_of_notMem`,
  `mixedHolonomyOf_mixedData_last_of_forall_mem`, `meets_of_mem_retainedBonds_last`,
  `isOn_of_forall_mem_retainedBonds_last`.
* **The counterexample** `not_forall_mixedCurvatureSmallOf_mixedData_of_flat`: at every depth `K`,
  every block factor `L`, every cube side `Mc ≥ 1` below the side of the finest torus, every
  separation and every family `A` of one-step maps, on the domain sequence with `Ω₀` the cube of
  side `Mc` at the origin (a proper subset of the torus) and `Ω_k = ∅` for `k ≥ 1`, a FLAT field
  (every plaquette holonomy `1`; a pure gauge) has mixed data violating `MixedCurvatureSmallOf` at
  every `ε₁ ≤ ‖w - 1‖`, `w ∈ SU(n)` arbitrary: no bound on the plaquettes implies the full
  condition on these cube sequences. The value lemma
  `exists_mixedHolonomyOf_mixedData_eq_of_flat` exhibits the plaquette of `Λ_0` at the outer
  corner of the cube whose mixed holonomy is `w`, while the same data satisfy
  `MixedCurvatureSmallOnDefinedOf` at every `ε₁ > 0`;
  `not_forall_mixedCurvatureSmallOf_mixedData_of_flat_two` is the case `w = -1 ∈ SU(2)`, every
  `ε₁ ≤ 2`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace Matrix.specialUnitaryGroup

/-- **`SU(2)` has an element at distance at least `2` from `1`**: `-1`. -/
theorem exists_two_le_norm_sub_one :
    ∃ g : specialUnitaryGroup (Fin 2) ℂ, 2 ≤ ‖(g : Matrix (Fin 2) (Fin 2) ℂ) - 1‖ := by
  have hmem : (-1 : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ := by
    rw [mem_specialUnitaryGroup_iff, mem_unitaryGroup_iff]
    exact ⟨by simp, by simp [det_neg]⟩
  have h : (-1 : Matrix (Fin 2) (Fin 2) ℂ) - 1 = diagonal fun _ ↦ (-2 : ℂ) := by
    ext i j
    by_cases hij : i = j
    · subst hij
      norm_num
    · simp [hij]
  refine ⟨⟨-1, hmem⟩, ?_⟩
  change 2 ≤ ‖(-1 : Matrix (Fin 2) (Fin 2) ℂ) - 1‖
  rw [h, l2_opNorm_diagonal]
  refine le_trans ?_ (norm_le_pi_norm (fun _ : Fin 2 ↦ (-2 : ℂ)) 0)
  simp

end Matrix.specialUnitaryGroup

namespace LatticeGauge.LargeField

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  {L N K : ℕ} [NeZero L] [NeZero N] {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}

section Finest

variable {A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j}

/-- **On the finest level a bond of the data reads the field**: the data of `U` there are `U`. -/
theorem mixedLinkOf_mixedData_last_of_mem {U : LevelField ι n L N K}
    {b : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hb : b ∈ retainedBonds L N K Ω (Fin.last K)) :
    mixedLinkOf Ω (fun i b ↦ mixedData Ω U i b A) A (Fin.last K) b = U b := by
  unfold mixedLinkOf
  rw [dite_eq_left_of_eq_true (eq_true hb)]
  exact finestAverage_self_apply_of_map U b A

/-- **On the finest level the full condition reads `1` on a bond off the data**: on the outer
boundary of `Ω₀`, on a bond of a plaquette of `Λ_0` with no end point in `Ω₀`, where the print
(CMP 102b (7): "then it means that `y, z ∈ Λ_{j−1}`") defines nothing. -/
theorem mixedLinkOf_last_of_notMem {Φ : MixedField ι n L N K Ω}
    {b : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hb : b ∉ retainedBonds L N K Ω (Fin.last K)) : mixedLinkOf Ω Φ A (Fin.last K) b = 1 := by
  unfold mixedLinkOf
  split_ifs with h₁ h₂
  · exact absurd h₁ hb
  · simp at h₂
  · rfl

/-- **On the finest level a plaquette whose four bonds are data reads the field**: its mixed
holonomy is the plaquette holonomy of `U`, for any one-step maps `A`. -/
theorem mixedHolonomyOf_mixedData_last_of_forall_mem {U : LevelField ι n L N K}
    {p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι}
    (hp : ∀ b ∈ p.links (Pi.single · 1), b ∈ retainedBonds L N K Ω (Fin.last K)) :
    mixedHolonomyOf Ω (fun i b ↦ mixedData Ω U i b A) A (Fin.last K) p =
      plaquetteHolonomy (Pi.single · 1) U p :=
  plaquetteHolonomy_congr_of_links fun b hb ↦ mixedLinkOf_mixedData_last_of_mem (hp b hb)

/-- **A bond of the data on the finest level meets `Ω₀`**: one of its end points is in `Λ_0`. -/
theorem meets_of_mem_retainedBonds_last {b : LatticeLink (ι → ZMod (towerSize L N K)) ι}
    (hb : b ∈ retainedBonds L N K Ω (Fin.last K)) :
    b.Meets (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) := by
  have hsub : ∀ y : ι → ZMod (towerSize L N K), y ∈ levelSites L N K Ω K → y ∈ Ω 0 := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.1 hy
    rw [towerIndex_self] at hxy
    subst hxy
    exact (Finset.mem_filter.1 hx).1
  rcases (mem_retainedBonds.1 hb).1 with h | h
  · exact Or.inl (hsub _ h)
  · exact Or.inr (hsub _ h)

/-- **A plaquette of the finest level whose four bonds are data lies on `Ω₀`**
(`LatticePlaquette.IsOn`). -/
theorem isOn_of_forall_mem_retainedBonds_last
    {p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι}
    (hp : ∀ b ∈ p.links (Pi.single · 1), b ∈ retainedBonds L N K Ω (Fin.last K)) :
    p.IsOn (Pi.single · 1) (Ω 0 : Set (ι → ZMod (towerSize L N K))) :=
  ⟨meets_of_mem_retainedBonds_last (hp _ (by simp [LatticePlaquette.mem_links])),
    meets_of_mem_retainedBonds_last (hp _ (by simp [LatticePlaquette.mem_links])),
    meets_of_mem_retainedBonds_last (hp _ (by simp [LatticePlaquette.mem_links])),
    meets_of_mem_retainedBonds_last (hp _ (by simp [LatticePlaquette.mem_links]))⟩

/-- **On the torus the two conditions agree** (`Ω₀ = univ`): every bond of a plaquette of `Λ_0`
then meets `Ω₀`, so it is data (`mem_retainedBonds_of_isMixedPlaquette_of_mem_image`). -/
theorem mixedCurvatureSmallOnDefinedOf_iff_of_eq_univ {Mc : ℕ} {ϱ : ℝ}
    (hΩ : IsDomainSequence L N K Mc ϱ Ω) (h0 : Ω 0 = univ) {ε₁ : ℝ}
    {Φ : MixedField ι n L N K Ω} :
    MixedCurvatureSmallOnDefinedOf Ω ε₁ Φ A ↔ MixedCurvatureSmallOf Ω ε₁ Φ A := by
  refine ⟨fun h i p hp ↦ h i p hp ?_, MixedCurvatureSmallOf.mixedCurvatureSmallOnDefinedOf⟩
  rcases Nat.lt_or_ge (i : ℕ) K with hlt | hge
  · exact Or.inl hlt
  · have hiK : (i : ℕ) = K := le_antisymm (Nat.le_of_lt_succ i.isLt) hge
    refine Or.inr fun b hb ↦
      mem_retainedBonds_of_isMixedPlaquette_of_mem_image hΩ hiK hp hb (Or.inl ?_)
    obtain rfl : i = Fin.last K := Fin.ext hiK
    rw [h0]
    exact Finset.mem_image.2 ⟨b.site, Finset.mem_univ _, towerIndex_self _⟩

end Finest

section Counterexample

/-- **The value of the full condition at the outer corner of a cube is arbitrary on flat data**
(CMP 102b (7) at `j = 0`; the finding on the outer boundary of `Ω₀`). On the domain sequence with
`Ω₀` the cube of side `Mc ≥ 1` at the origin of the finest torus (side `> Mc`) and `Ω_k = ∅` for
`k ≥ 1`, at every depth `K` and for every family `A` of one-step maps, for every `w ∈ SU(n)` there
is a flat field `V` (a pure gauge: every plaquette holonomy is `1`) and a plaquette `p` of `Λ_0`
(the plaquette at `s = (Mc - 1) e_μ` in the directions `μ < ν`, with the corners `s + e_μ`,
`s + e_μ + e_ν` outside `Ω₀`) whose mixed holonomy of the data of `V` is `w`: the bond
`⟨s + e_μ, ν⟩` has no end point in `Ω₀` and `mixedLinkOf` reads `1` there. The same data satisfy
`MixedCurvatureSmallOnDefinedOf` at every `ε₁ > 0`. The gauge function is `w⁻¹` at `s + e_μ`
and `1` elsewhere. -/
theorem exists_mixedHolonomyOf_mixedData_eq_of_flat {Mc : ℕ} {μ ν : ι} (hμν : μ < ν)
    (hMc : 1 ≤ Mc) (hMcT : Mc < towerSize L N K) (hΩ : ∀ k, 1 ≤ k → Ω k = ∅)
    (hΩ0 : Ω 0 = univ.filter fun x ↦ ∀ κ, (x κ).val / Mc = 0)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (w : Matrix.specialUnitaryGroup n ℂ) :
    ∃ V : LevelField ι n L N K, (∀ q, plaquetteHolonomy (Pi.single · 1) V q = 1) ∧
      ∃ p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι,
        IsMixedPlaquette Ω (Fin.last K) p ∧
        mixedHolonomyOf Ω (fun i b ↦ mixedData Ω V i b A) A (Fin.last K) p = w ∧
        ∀ ε₁ : ℝ, 0 < ε₁ →
          MixedCurvatureSmallOnDefinedOf Ω ε₁ (fun i b ↦ mixedData Ω V i b A) A := by
  have hT : 1 < towerSize L N K := by omega
  have : Fact (1 < towerSize L N K) := ⟨hT⟩
  have h10 : (1 : ZMod (towerSize L N K)) ≠ 0 := one_ne_zero
  have hνμ : ν ≠ μ := hμν.ne'
  have hseq : IsDomainSequence L N K Mc 0 Ω :=
    (isDomainSequence_iff_of_forall_eq_empty hΩ).2 fun x y hxy hx ↦ by
      rw [hΩ0, Finset.mem_filter] at hx ⊢
      exact ⟨Finset.mem_univ y, fun κ ↦ (hxy κ).symm.trans (hx.2 κ)⟩
  obtain ⟨s, hs⟩ : ∃ s : ι → ZMod (towerSize L N K),
      s = Pi.single μ ((Mc - 1 : ℕ) : ZMod (towerSize L N K)) := ⟨_, rfl⟩
  have hsμ : s μ + 1 = (Mc : ZMod (towerSize L N K)) := by
    rw [hs, Pi.single_eq_same, Nat.cast_sub hMc, Nat.cast_one, sub_add_cancel]
  have hsν : s ν = 0 := by rw [hs, Pi.single_eq_of_ne hνμ]
  have hs0 : s ∈ Ω 0 := by
    rw [hΩ0, Finset.mem_filter]
    refine ⟨Finset.mem_univ s, fun κ ↦ ?_⟩
    rcases eq_or_ne κ μ with rfl | hκ
    · rw [hs, Pi.single_eq_same,
        ZMod.val_natCast_of_lt (show Mc - 1 < towerSize L N K by omega)]
      exact Nat.div_eq_of_lt (by omega)
    · rw [hs, Pi.single_eq_of_ne hκ, ZMod.val_zero, Nat.zero_div]
  have hout : ∀ x : ι → ZMod (towerSize L N K), x μ = (Mc : ZMod (towerSize L N K)) →
      x ∉ Ω 0 := by
    intro x hx hmem
    rw [hΩ0, Finset.mem_filter] at hmem
    have h := hmem.2 μ
    rw [hx, ZMod.val_natCast_of_lt hMcT, Nat.div_self (show 0 < Mc by omega)] at h
    exact one_ne_zero h
  have hne : ∀ x y : ι → ZMod (towerSize L N K), x ν = 1 → y ν = 0 → x ≠ y :=
    fun x y hx hy h ↦ h10 (hx.symm.trans ((congrFun h ν).trans hy))
  have hμ1 : (s + Pi.single μ 1 : ι → ZMod (towerSize L N K)) μ =
      (Mc : ZMod (towerSize L N K)) := by
    rw [Pi.add_apply, Pi.single_eq_same, hsμ]
  have hμ2 : (s + Pi.single μ 1 + Pi.single ν 1 : ι → ZMod (towerSize L N K)) μ =
      (Mc : ZMod (towerSize L N K)) := by
    rw [Pi.add_apply, Pi.single_eq_of_ne hμν.ne, add_zero, hμ1]
  have hν1 : (s + Pi.single ν 1 : ι → ZMod (towerSize L N K)) ν = 1 := by
    rw [Pi.add_apply, hsν, Pi.single_eq_same, zero_add]
  have hν0 : (s + Pi.single μ 1 : ι → ZMod (towerSize L N K)) ν = 0 := by
    rw [Pi.add_apply, hsν, Pi.single_eq_of_ne hνμ, add_zero]
  have hν2 : (s + Pi.single ν 1 + Pi.single μ 1 : ι → ZMod (towerSize L N K)) ν = 1 := by
    rw [Pi.add_apply, hν1, Pi.single_eq_of_ne hνμ, add_zero]
  have hss : s ≠ s + Pi.single μ 1 := by
    intro h
    have h' := congrFun h μ
    rw [Pi.add_apply, Pi.single_eq_same] at h'
    exact h10 (add_left_cancel (h'.symm.trans (add_zero (s μ)).symm))
  have hne31 : s + Pi.single ν 1 ≠ s + Pi.single μ 1 := hne _ _ hν1 hν0
  have hne32 : s + Pi.single ν 1 + Pi.single μ 1 ≠ s + Pi.single μ 1 := hne _ _ hν2 hν0
  obtain ⟨u, hu⟩ : ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
      u = Pi.mulSingle (s + Pi.single μ 1) w⁻¹ := ⟨_, rfl⟩
  have hu1 : ∀ x, x ≠ s + Pi.single μ 1 → u x = 1 := fun x hx ↦ by
    rw [hu, Pi.mulSingle_eq_of_ne hx]
  have hu2 : u (s + Pi.single μ 1) = w⁻¹ := by rw [hu, Pi.mulSingle_eq_same]
  obtain ⟨V, hV⟩ : ∃ V : LevelField ι n L N K,
      V = gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u 1 := ⟨_, rfl⟩
  have hflat : ∀ q, plaquetteHolonomy (Pi.single · 1) V q = 1 := by
    intro q
    rw [hV, plaquetteHolonomy_gaugeTransform]
    simp [plaquetteHolonomy, squareHolonomy]
  have hVapp : ∀ l, V l = u l.site * (u (l.site + Pi.single l.dir 1))⁻¹ := by
    intro l
    rw [hV, gaugeTransform_apply, Pi.one_apply, mul_one]
    rfl
  have hp : IsMixedPlaquette Ω (Fin.last K) ⟨s, μ, ν, hμν⟩ := by
    have hnone : ∀ y : ι → ZMod (towerSize L N K),
        y ∉ (Ω (K - K + 1)).image (towerIndex L N K K) := by
      intro y
      rw [Nat.sub_self, zero_add, hΩ 1 le_rfl, Finset.image_empty]
      exact Finset.notMem_empty y
    have hsimg : s ∈ (Ω (K - K)).image (towerIndex L N K K) := by
      rw [Nat.sub_self]
      exact Finset.mem_image.2 ⟨s, hs0, towerIndex_self s⟩
    unfold IsMixedPlaquette
    exact ⟨Or.inl hsimg, Or.inr ⟨hnone _, hnone _, hnone _, hnone _⟩⟩
  have hret : ∀ {b : LatticeLink (ι → ZMod (towerSize L N K)) ι},
      b ∈ (⟨s, μ, ν, hμν⟩ : LatticePlaquette (ι → ZMod (towerSize L N K)) ι).links
        (Pi.single · 1) → b.site = s → b ∈ retainedBonds L N K Ω (Fin.last K) := by
    intro b hb hbs
    refine mem_retainedBonds_of_isMixedPlaquette_of_mem_image hseq (Fin.val_last K) hp hb
      (Or.inl ?_)
    rw [hbs]
    exact Finset.mem_image.2 ⟨s, hs0, towerIndex_self s⟩
  have hnot : ∀ b : LatticeLink (ι → ZMod (towerSize L N K)) ι, b.site ∉ Ω 0 →
      b.site + Pi.single b.dir 1 ∉ Ω 0 → b ∉ retainedBonds L N K Ω (Fin.last K) := by
    intro b h₁ h₂ hb
    rcases meets_of_mem_retainedBonds_last hb with h | h
    · exact h₁ h
    · exact h₂ h
  have hr1 : (⟨s, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∈
      retainedBonds L N K Ω (Fin.last K) :=
    hret (by simp [LatticePlaquette.mem_links]) rfl
  have hr4 : (⟨s, ν⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∈
      retainedBonds L N K Ω (Fin.last K) :=
    hret (by simp [LatticePlaquette.mem_links]) rfl
  have h1 : mixedLinkOf Ω (fun i b ↦ mixedData Ω V i b A) A (Fin.last K)
      (⟨s, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) = w :=
    (mixedLinkOf_mixedData_last_of_mem hr1).trans (by rw [hVapp]; simp [hu1 s hss, hu2])
  have h2 : mixedLinkOf Ω (fun i b ↦ mixedData Ω V i b A) A (Fin.last K)
      (⟨s + Pi.single μ 1, ν⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) = 1 :=
    mixedLinkOf_last_of_notMem (hnot ⟨s + Pi.single μ 1, ν⟩ (hout _ hμ1) (hout _ hμ2))
  have h3 : mixedLinkOf Ω (fun i b ↦ mixedData Ω V i b A) A (Fin.last K)
      (⟨s + Pi.single ν 1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) = 1 := by
    by_cases hr3 : (⟨s + Pi.single ν 1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ∈
        retainedBonds L N K Ω (Fin.last K)
    · exact (mixedLinkOf_mixedData_last_of_mem hr3).trans
        (by rw [hVapp]; simp [hu1 _ hne31, hu1 _ hne32])
    · exact mixedLinkOf_last_of_notMem hr3
  have h4 : mixedLinkOf Ω (fun i b ↦ mixedData Ω V i b A) A (Fin.last K)
      (⟨s, ν⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) = 1 :=
    (mixedLinkOf_mixedData_last_of_mem hr4).trans (by rw [hVapp]; simp [hu1 s hss, hu1 _ hne31])
  obtain ⟨W, hW⟩ : ∃ W : LatticeLink (ι → ZMod (towerSize L N K)) ι →
      Matrix.specialUnitaryGroup n ℂ, W = fun l ↦ if l = ⟨s, μ⟩ then w else 1 := ⟨_, rfl⟩
  have hW1 : W ⟨s, μ⟩ = w := by rw [hW]; simp
  have hWo : ∀ l, l ≠ ⟨s, μ⟩ → W l = 1 := fun l hl ↦ by rw [hW]; simp [hl]
  have hsν1 : s + Pi.single ν 1 ≠ s := hne _ _ hν1 hsν
  have hne2 : (⟨s + Pi.single μ 1, ν⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ≠
      ⟨s, μ⟩ := fun h ↦ hνμ (congrArg LatticeLink.dir h)
  have hne3 : (⟨s + Pi.single ν 1, μ⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ≠
      ⟨s, μ⟩ := fun h ↦ hsν1 (congrArg LatticeLink.site h)
  have hne4 : (⟨s, ν⟩ : LatticeLink (ι → ZMod (towerSize L N K)) ι) ≠ ⟨s, μ⟩ :=
    fun h ↦ hνμ (congrArg LatticeLink.dir h)
  have hlinks : ∀ l ∈ (⟨s, μ, ν, hμν⟩ : LatticePlaquette (ι → ZMod (towerSize L N K)) ι).links
      (Pi.single · 1), mixedLinkOf Ω (fun i b ↦ mixedData Ω V i b A) A (Fin.last K) l = W l := by
    intro l hl
    rcases LatticePlaquette.mem_links.1 hl with rfl | rfl | rfl | rfl
    · exact h1.trans hW1.symm
    · exact h2.trans (hWo _ hne2).symm
    · exact h3.trans (hWo _ hne3).symm
    · exact h4.trans (hWo _ hne4).symm
  have hWval : plaquetteHolonomy (Pi.single · 1) W
      (⟨s, μ, ν, hμν⟩ : LatticePlaquette (ι → ZMod (towerSize L N K)) ι) = w := by
    simp [plaquetteHolonomy, squareHolonomy, hW1, hWo _ hne2, hWo _ hne3, hWo _ hne4]
  refine ⟨V, hflat, ⟨s, μ, ν, hμν⟩, hp, (plaquetteHolonomy_congr_of_links hlinks).trans hWval,
    ?_⟩
  · intro ε₁ hε₁ i p hpi hdef
    have hiK : (i : ℕ) = K := by
      by_contra hne'
      have := i.isLt
      have hempty := hΩ (K - i) (by omega)
      rcases hpi.1 with h | h | h | h <;> rw [hempty] at h <;> simp at h
    have hall : ∀ b ∈ p.links (Pi.single · 1), b ∈ retainedBonds L N K Ω i :=
      hdef.resolve_left (by omega)
    obtain rfl : i = Fin.last K := Fin.ext hiK
    rw [mixedHolonomyOf_mixedData_last_of_forall_mem (K := K) hall, hflat]
    simpa using hε₁

/-- **The full condition (7) is not implied by any bound on the plaquettes on the cube sequences
of the statement** (CMP 102b (7) at `j = 0`; the statement-level finding on the outer boundary
of `Ω₀`). At every depth `K`, block factor `L`, cube side `1 ≤ Mc` below the side of the finest
torus, separation `ϱ` and family `A` of one-step maps: the sequence with `Ω₀` the cube of side `Mc`
at the origin and `Ω_k = ∅` for `k ≥ 1` is a domain sequence, `Ω₀` is not the torus, and for every
`w ∈ SU(n)` and every `ε₁ ≤ ‖w - 1‖` it is FALSE that every flat field (every plaquette holonomy
equal to `1`, the print's hypothesis in its strongest form) has mixed data with
`MixedCurvatureSmallOf` at `ε₁` (`exists_mixedHolonomyOf_mixedData_eq_of_flat`). The print defines
nothing on the bond where the carrier reads `1`; the faithful condition is
`MixedCurvatureSmallOnDefinedOf`. -/
theorem not_forall_mixedCurvatureSmallOf_mixedData_of_flat {Mc : ℕ} {μ ν : ι} (hμν : μ < ν)
    (hMc : 1 ≤ Mc) (hMcT : Mc < towerSize L N K) (ϱ : ℝ) (hΩ : ∀ k, 1 ≤ k → Ω k = ∅)
    (hΩ0 : Ω 0 = univ.filter fun x ↦ ∀ κ, (x κ).val / Mc = 0)
    (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j)
    (w : Matrix.specialUnitaryGroup n ℂ) {ε₁ : ℝ} (hε₁ : ε₁ ≤ ‖(w : Matrix n n ℂ) - 1‖) :
    IsDomainSequence L N K Mc ϱ Ω ∧ Ω 0 ≠ univ ∧
      ¬ ∀ V : LevelField ι n L N K, (∀ q, plaquetteHolonomy (Pi.single · 1) V q = 1) →
        MixedCurvatureSmallOf Ω ε₁ (fun i b ↦ mixedData Ω V i b A) A := by
  refine ⟨(isDomainSequence_iff_of_forall_eq_empty hΩ).2 fun x y hxy hx ↦ ?_, fun h ↦ ?_,
    fun H ↦ ?_⟩
  · rw [hΩ0, Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ y, fun κ ↦ (hxy κ).symm.trans (hx.2 κ)⟩
  · have hx : Pi.single μ ((Mc : ℕ) : ZMod (towerSize L N K)) ∈ Ω 0 := by
      rw [h]
      exact Finset.mem_univ _
    rw [hΩ0, Finset.mem_filter] at hx
    have h' := hx.2 μ
    rw [Pi.single_eq_same, ZMod.val_natCast_of_lt hMcT, Nat.div_self (show 0 < Mc by omega)]
      at h'
    exact one_ne_zero h'
  · obtain ⟨V, hflat, p, hp, hval, -⟩ :=
      exists_mixedHolonomyOf_mixedData_eq_of_flat hμν hMc hMcT hΩ hΩ0 A w
    have h := H V hflat (Fin.last K) p hp
    rw [hval] at h
    linarith

/-- **The counterexample in `SU(2)`** (`w = -1`): at every `ε₁ ≤ 2`, on the cube domain sequence
of `not_forall_mixedCurvatureSmallOf_mixedData_of_flat`, flat fields need not have mixed data with
`MixedCurvatureSmallOf` at `ε₁`. -/
theorem not_forall_mixedCurvatureSmallOf_mixedData_of_flat_two {Mc : ℕ} {μ ν : ι}
    (hμν : μ < ν) (hMc : 1 ≤ Mc) (hMcT : Mc < towerSize L N K) (ϱ : ℝ)
    (hΩ : ∀ k, 1 ≤ k → Ω k = ∅) (hΩ0 : Ω 0 = univ.filter fun x ↦ ∀ κ, (x κ).val / Mc = 0)
    (A : (j : ℕ) → LevelField ι (Fin 2) L N (j + 1) → LevelField ι (Fin 2) L N j)
    {ε₁ : ℝ} (hε₁ : ε₁ ≤ 2) :
    IsDomainSequence L N K Mc ϱ Ω ∧ Ω 0 ≠ univ ∧
      ¬ ∀ V : LevelField ι (Fin 2) L N K, (∀ q, plaquetteHolonomy (Pi.single · 1) V q = 1) →
        MixedCurvatureSmallOf Ω ε₁ (fun i b ↦ mixedData Ω V i b A) A := by
  obtain ⟨w, hw⟩ := Matrix.specialUnitaryGroup.exists_two_le_norm_sub_one
  exact not_forall_mixedCurvatureSmallOf_mixedData_of_flat hμν hMc hMcT ϱ hΩ hΩ0 A w
    (hε₁.trans hw)

end Counterexample

end LatticeGauge.LargeField
