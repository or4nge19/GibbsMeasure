/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.RelativeAxialGauge
public import GibbsMeasure.Model.LatticeGauge.AxialEstimateLocal
public import GibbsMeasure.Model.LatticeGauge.LargeField.PreparationTower
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbitDomain

/-!
# The relative averaged axial gauge: plaquette premise and uniqueness along the tower

T. Bałaban, CMP 99 (1985) 75, (1.19)–(1.20), with the averaged contour variables of CMP 109 (1987)
249, (0.11), relative to a background `U₀`. The existence of
`LargeField.exists_isDomainRelativeAxial` is restated with small plaquettes of the level averages
over the chain blocks in place of small contour diameters (the local Stokes bound), and the gauge
is shown unique along the tower.

* `norm_coe_pathHolonomy_sub_le_of_isPlaquetteBoundOver`: plaquettes over a block within `δ`
  give contour transports within `(2 d L)² δ`.
* `LargeField.exists_isDomainRelativeAxial_of_isPlaquetteBoundOver`: existence, plaquette premise.
* `exists_eq_of_isExpBarycenter_relativeContourVariable`: uniqueness at one site, given the gauge
  at the centre of its block.
* `LargeField.exists_eq_towerLift_of_relativeAxialGauge_of_covariant`: uniqueness along the tower,
  from the coarsest level down; `LargeField.exists_eq_of_isDomainRelativeAxial`: two gauges `1` at
  the lifts of the sites `levelSites` making `u · U` relative axial within a fixed `ρ` agree on
  `Ω 0`.
* `LargeField.exists_unique_isDomainRelativeAxial_of_isPlaquetteBoundOver`: both, plaquette premise.
-/

@[expose] public section

open NormedSpace Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- **Contour transports from small plaquettes over a block**: if the plaquettes of `V` over the
blocks of `S` are within `δ` of `1`, the transports along the contours of the family of `x` from
the centre of its block, a block of `S`, are within `(2 d L)² δ` of each other. -/
theorem norm_coe_pathHolonomy_sub_le_of_isPlaquetteBoundOver {L M : ℕ} [NeZero L] [NeZero M]
    {S : Set (ι → ZMod M)} {δ : ℝ}
    {V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    (h : IsPlaquetteBoundOver L M S δ (toUnitaryField V)) (hδ : 0 ≤ δ) {x : ι → ZMod (L * M)}
    (hx : torusBlockIndex L M x ∈ S) {Γ₁ Γ₂ : List (ι × Bool)}
    (h₁ : Γ₁ ∈ contourFamily (torusBlockOffset L M x))
    (h₂ : Γ₂ ∈ contourFamily (torusBlockOffset L M x)) :
    ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M (torusBlockIndex L M x)) Γ₁ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
      ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L M (torusBlockIndex L M x)) Γ₂ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ ≤
      ((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨μ⟩⟩
  · have e (o : List ι) : o = [] := match o with
      | [] => rfl
      | a :: _ => isEmptyElim a
    obtain ⟨o₁, -, -, rfl⟩ := mem_contourFamily.1 h₁
    obtain ⟨o₂, -, -, rfl⟩ := mem_contourFamily.1 h₂
    rw [e o₁, e o₂, sub_self, norm_zero]
    exact mul_nonneg (sq_nonneg _) hδ
  · have hb := norm_pathHolonomy_sub_le_of_contourFamily_of_box h hδ x μ hx h₁ h₂
    have e₁ := pathHolonomy_toUnitaryField V (torusBlockCenter L M (torusBlockIndex L M x)) Γ₁
    have e₂ := pathHolonomy_toUnitaryField V (torusBlockCenter L M (torusBlockIndex L M x)) Γ₂
    exact (congrArg₂ (fun a b : unitary (Matrix n n ℂ) ↦ ‖(a : Matrix n n ℂ) - b‖) e₁
      e₂).symm.trans_le hb

namespace LargeField

variable {L : ℕ} [NeZero L]

variable (n) in
/-- **The relative averaged axial gauge from small plaquettes on the chain blocks** (CMP 99 (1985)
75, (1.19)–(1.20), with the averaged contour variables of CMP 109 (0.11)): for every `r > 0` there
is `c > 0`, uniform in the torus, the depth, the domain sequence and the fields, such that if the
plaquettes of the averages of `U₀` and `U` over the blocks of `Ω_{K-m}` are within `c` of `1` on
every level, some `u · U`, `u = 1` at the lifts of the sites `levelSites` and with the mixed data
of `U`, is in the relative averaged axial gauge of `U₀` within `r`. -/
theorem exists_isDomainRelativeAxial_of_isPlaquetteBoundOver :
    ∀ r > 0, ∃ c > 0, ∀ (N K M : ℕ) [NeZero N] (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      ∀ U₀ U : LevelField ι n L N K,
      (∀ m < K, IsPlaquetteBoundOver L (towerSize L N m) ↑(domainCoarseSites Ω m) c
        (toUnitaryLevelField (finestAverage L N (m + 1) U₀))) →
      (∀ m < K, IsPlaquetteBoundOver L (towerSize L N m) ↑(domainCoarseSites Ω m) c
        (toUnitaryLevelField (finestAverage L N (m + 1) U))) →
      ∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧
        mixedData Ω (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          mixedData Ω U ∧
        IsDomainRelativeAxial r Ω U₀
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) := by
  intro r hr
  obtain ⟨δ, hδ, H⟩ := exists_isDomainRelativeAxial n (ι := ι) (L := L) r hr
  have key (a : ℝ) (ha : 0 ≤ a) : a * (δ / (a + 1)) < δ := by
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith
  have hc : 0 < δ / (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 + 1) := div_pos hδ (by positivity)
  refine ⟨_, hc, fun N K M _ ϱ Ω hΩ U₀ U h₀ h₁ ↦ H N K M ϱ Ω hΩ U₀ U
    (fun m hm x hx Γ₁ hΓ₁ Γ₂ hΓ₂ ↦ ?_) (fun m hm x hx Γ₁ hΓ₁ Γ₂ hΓ₂ ↦ ?_)⟩
  · exact (norm_coe_pathHolonomy_sub_le_of_isPlaquetteBoundOver
      (V := finestAverage L N (m + 1) U₀) (h₀ m hm) hc.le (Finset.mem_coe.2 hx) hΓ₁ hΓ₂).trans_lt
      (key _ (sq_nonneg _))
  · exact (norm_coe_pathHolonomy_sub_le_of_isPlaquetteBoundOver
      (V := finestAverage L N (m + 1) U) (h₁ m hm) hc.le (Finset.mem_coe.2 hx) hΓ₁ hΓ₂).trans_lt
      (key _ (sq_nonneg _))

end LargeField

/-- **The relative contour variable of a gauge transform**, along a contour of the family of `x`
from the centre `y` of its block: `(g(y) V(Γ)) g(x)⁻¹ V₀(Γ)⋆`. -/
theorem coe_relativeContourVariable_gaugeTransform_eq_mul_mul_star {L N : ℕ} [NeZero L]
    [NeZero N] (V₀ V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (g : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ) {x : ι → ZMod (L * N)}
    {Γ : List (ι × Bool)} (hΓ : Γ ∈ contourFamily (torusBlockOffset L N x)) :
    ((relativeContourVariable V₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g V) x Γ :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) =
      ((g (torusBlockCenter L N (torusBlockIndex L N x)) *
          pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
        (((g x)⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
      star ((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) := by
  rw [coe_relativeContourVariable_gaugeTransform,
    pathEnd_torusBlockCenter_of_mem_contourFamily x hΓ]
  rfl

variable (n) in
/-- **The relative averaged axial gauge is unique at a site**: for a contour choice `F` there are
`ρ > 0` and `δ > 0` such that, on every torus `(ℤ/LN)^ι`, if the transports of `V₀` and
`V` along the contours of the family of `x` have diameter below `δ`, two gauges equal at the centre
of the block of `x`, both making `1` an exponential barycenter within `ρ` of the relative contour
variables of the transformed field at `x`, agree at `x`. -/
theorem exists_eq_of_isExpBarycenter_relativeContourVariable {L : ℕ} [NeZero L]
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ ρ > 0, ∃ δ > 0, ∀ (N : ℕ) [NeZero N]
      (V₀ V : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
      (x : ι → ZMod (L * N)),
      (∀ Γ₁ ∈ F (torusBlockOffset L N x), ∀ Γ₂ ∈ F (torusBlockOffset L N x),
        ‖((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x)) Γ₁ :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
        ((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x)) Γ₂ :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ < δ) →
      (∀ Γ₁ ∈ F (torusBlockOffset L N x), ∀ Γ₂ ∈ F (torusBlockOffset L N x),
        ‖((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x)) Γ₁ :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
        ((pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x)) Γ₂ :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ < δ) →
      ∀ g g' : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ,
        g (torusBlockCenter L N (torusBlockIndex L N x)) =
          g' (torusBlockCenter L N (torusBlockIndex L N x)) →
        IsExpBarycenter ρ (fun Γ : F (torusBlockOffset L N x) ↦
          ((relativeContourVariable V₀ (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) g V) x Γ : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ)) 1 →
        IsExpBarycenter ρ (fun Γ : F (torusBlockOffset L N x) ↦
          ((relativeContourVariable V₀ (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) g' V) x Γ : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ)) 1 →
        g x = g' x := by
  classical
  have hne (q : ι → ℤ) : Nonempty ↥(F q) := (hF q).1.coe_sort
  choose ρf hρf H using fun q ↦
    haveI := hne q
    Matrix.exists_isExpBarycenter_mul_mul_star n ↥(F q)
  choose δf hδf H' using fun q ↦ H q (ρf q) (hρf q)
  have hS : (blockOffsets (ι := ι) L).Nonempty :=
    ⟨_, torusBlockOffset_mem_blockOffsets (L := L) (N := 1) (0 : ι → ZMod (L * 1))⟩
  refine ⟨(blockOffsets (ι := ι) L).inf' hS ρf, (Finset.lt_inf'_iff hS).2 fun q _ ↦ hρf q,
    (blockOffsets (ι := ι) L).inf' hS δf, (Finset.lt_inf'_iff hS).2 fun q _ ↦ hδf q, ?_⟩
  intro N _ V₀ V x hV₀ hV g g' hy hb hb'
  have hq := torusBlockOffset_mem_blockOffsets (L := L) (N := N) x
  have hmul (a b c : Matrix.specialUnitaryGroup n ℂ) :
      ‖((a * b : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
        ((a * c : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ = ‖(b : Matrix n n ℂ) - c‖ := by
    simpa only [mul_one] using norm_coe_specialUnitary_mul_mul_sub a 1 b c
  have hrel (h : (ι → ZMod (L * N)) → Matrix.specialUnitaryGroup n ℂ) :
      (fun Γ : F (torusBlockOffset L N x) ↦
        ((relativeContourVariable V₀ (gaugeTransform LatticeLink.site
          (LatticeLink.target (Pi.single · 1)) h V) x Γ : unitary (Matrix n n ℂ)) :
            Matrix n n ℂ)) = fun Γ : F (torusBlockOffset L N x) ↦
        ((h (torusBlockCenter L N (torusBlockIndex L N x)) *
          pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
          (((h x)⁻¹ : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) *
        star ((pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x)) Γ :
          Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) :=
    funext fun Γ ↦ coe_relativeContourVariable_gaugeTransform_eq_mul_mul_star V₀ V h
      ((hF _).2 Γ.2)
  rw [hrel g] at hb
  rw [hrel g', ← hy] at hb'
  exact inv_injective ((H' (torusBlockOffset L N x)
    (fun Γ ↦ g (torusBlockCenter L N (torusBlockIndex L N x)) *
      pathHolonomy (Pi.single · 1) V (torusBlockCenter L N (torusBlockIndex L N x)) Γ)
    (fun Γ ↦ pathHolonomy (Pi.single · 1) V₀ (torusBlockCenter L N (torusBlockIndex L N x)) Γ)
    (fun Γ Γ' ↦ (hmul _ _ _).trans_lt ((hV Γ Γ.2 Γ' Γ'.2).trans_le (Finset.inf'_le _ hq)))
    (fun Γ Γ' ↦ (hV₀ Γ Γ.2 Γ' Γ'.2).trans_le (Finset.inf'_le _ hq))).2 (g x)⁻¹ (g' x)⁻¹
    (hb.mono (Finset.inf'_le _ hq)) (hb'.mono (Finset.inf'_le _ hq)))

namespace LargeField

variable {L : ℕ} [NeZero L]

variable (n) in
/-- **The relative averaged axial gauge is unique along the tower**, for a contour choice `F` and
gauge-covariant one-step maps `A`: there are `ρ, δ > 0`, uniform in the torus, the depth, the
domains and the fields, such that if the contour transports of the averages of `U₀` and `U` on
the blocks of `Ω_{K-m}` have diameter below `δ`, two gauges `1` at the lifts of `levelSites` whose
transforms are in the relative axial gauge of `U₀` within `ρ` agree at the lifts of the sites of
`Ω_{K-m}` on every level `m ≤ K`. -/
theorem exists_eq_towerLift_of_relativeAxialGauge_of_covariant
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) :
    ∃ ρ > 0, ∃ δ > 0, ∀ (N K M : ℕ) [NeZero N] (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      ∀ (A : (j : ℕ) → LevelField ι n L N (j + 1) → LevelField ι n L N j),
      (∀ (j : ℕ) (u : (ι → ZMod (towerSize L N (j + 1))) → Matrix.specialUnitaryGroup n ℂ)
        (U : LevelField ι n L N (j + 1)),
        A j (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (u ∘ torusBlockCenter L (towerSize L N j)) (A j U)) →
      ∀ U₀ U : LevelField ι n L N K,
      (∀ m < K, ∀ x : ι → ZMod (L * towerSize L N m),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        ∀ Γ₁ ∈ F (torusBlockOffset L (towerSize L N m) x),
        ∀ Γ₂ ∈ F (torusBlockOffset L (towerSize L N m) x),
          ‖((pathHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (m + 1) U₀ b A)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₁ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
          ((pathHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (m + 1) U₀ b A)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₂ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ < δ) →
      (∀ m < K, ∀ x : ι → ZMod (L * towerSize L N m),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        ∀ Γ₁ ∈ F (torusBlockOffset L (towerSize L N m) x),
        ∀ Γ₂ ∈ F (torusBlockOffset L (towerSize L N m) x),
          ‖((pathHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (m + 1) U b A)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₁ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
          ((pathHolonomy (Pi.single · 1) (fun b ↦ finestAverage L N (m + 1) U b A)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₂ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ < δ) →
      ∀ u u' : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) →
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u' (towerLift L N K i z) = 1) →
      (∀ m < K, ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        IsExpBarycenter ρ (fun Γ : F (torusBlockOffset L (towerSize L N m) x) ↦
          ((relativeContourVariable (L := L) (N := towerSize L N m)
            (fun b ↦ finestAverage L N (m + 1) U₀ b A)
            (fun b ↦ finestAverage L N (m + 1) (gaugeTransform LatticeLink.site
              (LatticeLink.target (Pi.single · 1)) u U) b A) x Γ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1) →
      (∀ m < K, ∀ x ∉ Set.range (torusBlockCenter L (towerSize L N m)),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        IsExpBarycenter ρ (fun Γ : F (torusBlockOffset L (towerSize L N m) x) ↦
          ((relativeContourVariable (L := L) (N := towerSize L N m)
            (fun b ↦ finestAverage L N (m + 1) U₀ b A)
            (fun b ↦ finestAverage L N (m + 1) (gaugeTransform LatticeLink.site
              (LatticeLink.target (Pi.single · 1)) u' U) b A) x Γ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1) →
      ∀ m ≤ K, ∀ z ∈ domainCoarseSites Ω m, u (towerLift L N K m z) = u' (towerLift L N K m z) := by
  obtain ⟨ρ, hρ, δ, hδ, H⟩ := exists_eq_of_isExpBarycenter_relativeContourVariable n (L := L) hF
  refine ⟨ρ, hρ, δ, hδ, ?_⟩
  intro N K M _ ϱ Ω hΩ A hA U₀ U hU₀ hU u u' hu hu' hax hax' m
  induction m with
  | zero =>
    intro _ z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    have hz0 : towerIndex L N K 0 x ∈ levelSites L N K Ω 0 :=
      (hΩ.towerIndex_mem_levelSites_iff (Nat.zero_le K) x).2 ⟨hx, fun h ↦ absurd h (lt_irrefl 0)⟩
    rw [hu 0 (Nat.zero_le K) _ hz0, hu' 0 (Nat.zero_le K) _ hz0]
  | succ m ih =>
    intro hm z hz
    have hmK : m < K := hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    by_cases hxm : x ∈ Ω (K - m)
    · have hp : torusBlockIndex L (towerSize L N m) (towerIndex L N K (m + 1) x) ∈
          domainCoarseSites Ω m := by
        rw [torusBlockIndex_towerIndex_succ hm x]
        exact Finset.mem_image.2 ⟨x, hxm, rfl⟩
      by_cases hc : towerIndex L N K (m + 1) x ∈ Set.range (torusBlockCenter L (towerSize L N m))
      · obtain ⟨w, hw⟩ := hc
        have hwp : torusBlockIndex L (towerSize L N m) (towerIndex L N K (m + 1) x) = w :=
          (congrArg (torusBlockIndex L (towerSize L N m)) hw).symm.trans
            (torusBlockIndex_torusBlockCenter w)
        have e : towerLift L N K (m + 1) (towerIndex L N K (m + 1) x) = towerLift L N K m w :=
          (congrArg (towerLift L N K (m + 1)) hw.symm).trans (towerLift_succ_torusBlockCenter hmK w)
        exact (congrArg u e).trans ((ih hmK.le w (hwp ▸ hp)).trans (congrArg u' e).symm)
      · have e := finestAverage_gaugeTransform_of_covariant hA hm u U
        have e' := finestAverage_gaugeTransform_of_covariant hA hm u' U
        have hb := (congrArg (fun V : LatticeLink (ι → ZMod (L * towerSize L N m)) ι →
            Matrix.specialUnitaryGroup n ℂ ↦
          IsExpBarycenter ρ (fun Γ : F (torusBlockOffset L (towerSize L N m)
              (towerIndex L N K (m + 1) x)) ↦
            ((relativeContourVariable (L := L) (N := towerSize L N m)
              (fun b ↦ finestAverage L N (m + 1) U₀ b A) V (towerIndex L N K (m + 1) x) Γ :
                unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1) e).mp (hax m hmK _ hc hp)
        have hb' := (congrArg (fun V : LatticeLink (ι → ZMod (L * towerSize L N m)) ι →
            Matrix.specialUnitaryGroup n ℂ ↦
          IsExpBarycenter ρ (fun Γ : F (torusBlockOffset L (towerSize L N m)
              (towerIndex L N K (m + 1) x)) ↦
            ((relativeContourVariable (L := L) (N := towerSize L N m)
              (fun b ↦ finestAverage L N (m + 1) U₀ b A) V (towerIndex L N K (m + 1) x) Γ :
                unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1) e').mp (hax' m hmK _ hc hp)
        exact H (towerSize L N m) (fun b ↦ finestAverage L N (m + 1) U₀ b A)
          (fun b ↦ finestAverage L N (m + 1) U b A) (towerIndex L N K (m + 1) x)
          (hU₀ m hmK _ hp) (hU m hmK _ hp) (u ∘ towerLift L N K (m + 1))
          (u' ∘ towerLift L N K (m + 1))
          ((congrArg u (towerLift_succ_torusBlockCenter hmK
              (torusBlockIndex L (towerSize L N m) (towerIndex L N K (m + 1) x)))).trans
            ((ih hmK.le _ hp).trans (congrArg u' (towerLift_succ_torusBlockCenter hmK
              (torusBlockIndex L (towerSize L N m) (towerIndex L N K (m + 1) x)))).symm))
          hb hb'
    · have hl : towerIndex L N K (m + 1) x ∈ levelSites L N K Ω (m + 1) :=
        (hΩ.towerIndex_mem_levelSites_iff hm x).2
          ⟨hx, fun _ h ↦ hxm (by rwa [show K - (m + 1) + 1 = K - m by omega] at h)⟩
      rw [hu (m + 1) hm _ hl, hu' (m + 1) hm _ hl]

variable (n) in
/-- **The relative averaged axial gauge `IsDomainRelativeAxial` is unique on `Ω 0`**: there are
`ρ > 0` and `δ > 0`, uniform in the torus, the depth, the domain sequence and the fields, such that
if the transports of the averages of `U₀` and `U` along the contours from the centres of the blocks
of `Ω_{K-m}` have diameter below `δ` on every level, two gauges `u`, `u'`, `1` at the lifts of the
sites `levelSites`, with `u · U` and `u' · U` in the relative averaged axial gauge of `U₀` within
`ρ`, agree at every site of `Ω 0`. -/
theorem exists_eq_of_isDomainRelativeAxial :
    ∃ ρ > 0, ∃ δ > 0, ∀ (N K M : ℕ) [NeZero N] (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      ∀ U₀ U : LevelField ι n L N K,
      (∀ m < K, ∀ x : ι → ZMod (L * towerSize L N m),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        ∀ Γ₁ ∈ contourFamily (torusBlockOffset L (towerSize L N m) x),
        ∀ Γ₂ ∈ contourFamily (torusBlockOffset L (towerSize L N m) x),
          ‖((pathHolonomy (Pi.single · 1) (finestAverage L N (m + 1) U₀)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₁ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
          ((pathHolonomy (Pi.single · 1) (finestAverage L N (m + 1) U₀)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₂ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ < δ) →
      (∀ m < K, ∀ x : ι → ZMod (L * towerSize L N m),
        torusBlockIndex L (towerSize L N m) x ∈ domainCoarseSites Ω m →
        ∀ Γ₁ ∈ contourFamily (torusBlockOffset L (towerSize L N m) x),
        ∀ Γ₂ ∈ contourFamily (torusBlockOffset L (towerSize L N m) x),
          ‖((pathHolonomy (Pi.single · 1) (finestAverage L N (m + 1) U)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₁ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
          ((pathHolonomy (Pi.single · 1) (finestAverage L N (m + 1) U)
              (torusBlockCenter L (towerSize L N m) (torusBlockIndex L (towerSize L N m) x)) Γ₂ :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ < δ) →
      ∀ u u' : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) →
      (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u' (towerLift L N K i z) = 1) →
      IsDomainRelativeAxial ρ Ω U₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) →
      IsDomainRelativeAxial ρ Ω U₀
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u' U) →
      ∀ x ∈ Ω 0, u x = u' x := by
  obtain ⟨ρ, hρ, δ, hδ, H⟩ := exists_eq_towerLift_of_relativeAxialGauge_of_covariant n (L := L)
    (isContourChoice_contourFamily (ι := ι))
  refine ⟨ρ, hρ, δ, hδ, fun N K M _ ϱ Ω hΩ U₀ U hU₀ hU u u' hu hu' hax hax' x hx ↦ ?_⟩
  have h := H N K M ϱ Ω hΩ (fun j (V : LevelField ι n L N (j + 1)) ↦
      torusSpecialUnitaryBlockAverageMap L (towerSize L N j) V)
    (fun _ v V ↦ torusSpecialUnitaryBlockAverageMap_gaugeTransform v V) U₀ U hU₀ hU u u' hu hu'
    (fun m hm y hy hyd ↦ hax m hm y hy hyd) (fun m hm y hy hyd ↦ hax' m hm y hy hyd) K le_rfl x
    (Finset.mem_image.2 ⟨x, by rwa [Nat.sub_self], towerIndex_self x⟩)
  have e : towerLift L N K K x = x :=
    (towerLift_eq_levelEmbed le_rfl x).trans (levelEmbed_last_apply K x)
  exact (congrArg u e).symm.trans (h.trans (congrArg u' e))

variable (n) in
/-- **The relative averaged axial gauge from small plaquettes, with its uniqueness**: there is
`ρ > 0` such that for every `r > 0` there is `c > 0`, uniform in the torus, the depth, the domains
and the fields, such that if the plaquettes of the averages of `U₀` and `U` over the blocks of
`Ω_{K-m}` are within `c` of `1`, the conclusion of
`exists_isDomainRelativeAxial_of_isPlaquetteBoundOver` holds within `r`, and two gauges `1` at the
lifts of `levelSites` whose transforms are in that gauge within `ρ` agree on `Ω 0`. -/
theorem exists_unique_isDomainRelativeAxial_of_isPlaquetteBoundOver :
    ∃ ρ > 0, ∀ r > 0, ∃ c > 0, ∀ (N K M : ℕ) [NeZero N] (ϱ : ℝ)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))), IsDomainSequence L N K M ϱ Ω →
      ∀ U₀ U : LevelField ι n L N K,
      (∀ m < K, IsPlaquetteBoundOver L (towerSize L N m) ↑(domainCoarseSites Ω m) c
        (toUnitaryLevelField (finestAverage L N (m + 1) U₀))) →
      (∀ m < K, IsPlaquetteBoundOver L (towerSize L N m) ↑(domainCoarseSites Ω m) c
        (toUnitaryLevelField (finestAverage L N (m + 1) U))) →
      (∃ u : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) ∧
        mixedData Ω (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) =
          mixedData Ω U ∧
        IsDomainRelativeAxial r Ω U₀
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U)) ∧
      ∀ u u' : (ι → ZMod (towerSize L N K)) → Matrix.specialUnitaryGroup n ℂ,
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u (towerLift L N K i z) = 1) →
        (∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i, u' (towerLift L N K i z) = 1) →
        IsDomainRelativeAxial ρ Ω U₀
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) →
        IsDomainRelativeAxial ρ Ω U₀
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u' U) →
        ∀ x ∈ Ω 0, u x = u' x := by
  obtain ⟨ρ, hρ, δ, hδ, Hu⟩ := exists_eq_of_isDomainRelativeAxial n (ι := ι) (L := L)
  refine ⟨ρ, hρ, fun r hr ↦ ?_⟩
  obtain ⟨c₁, hc₁, He⟩ := exists_isDomainRelativeAxial_of_isPlaquetteBoundOver n (ι := ι) (L := L)
    r hr
  have key (a : ℝ) (ha : 0 ≤ a) : a * (δ / (a + 1)) < δ := by
    rw [← mul_div_assoc, div_lt_iff₀ (by linarith)]
    nlinarith
  have hc₂ : 0 < δ / (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 + 1) := div_pos hδ (by positivity)
  refine ⟨min c₁ (δ / (((2 * Fintype.card ι * L : ℕ) : ℝ) ^ 2 + 1)), lt_min hc₁ hc₂,
    fun N K M _ ϱ Ω hΩ U₀ U h₀ h₁ ↦ ⟨He N K M ϱ Ω hΩ U₀ U
      (fun m hm p hp ↦ (h₀ m hm p hp).trans (min_le_left _ _))
      (fun m hm p hp ↦ (h₁ m hm p hp).trans (min_le_left _ _)),
      Hu N K M ϱ Ω hΩ U₀ U (fun m hm x hx Γ₁ hΓ₁ Γ₂ hΓ₂ ↦ ?_)
        (fun m hm x hx Γ₁ hΓ₁ Γ₂ hΓ₂ ↦ ?_)⟩⟩
  · exact (norm_coe_pathHolonomy_sub_le_of_isPlaquetteBoundOver
      (V := finestAverage L N (m + 1) U₀) (fun p hp ↦ (h₀ m hm p hp).trans (min_le_right _ _))
      hc₂.le (Finset.mem_coe.2 hx) hΓ₁ hΓ₂).trans_lt (key _ (sq_nonneg _))
  · exact (norm_coe_pathHolonomy_sub_le_of_isPlaquetteBoundOver
      (V := finestAverage L N (m + 1) U) (fun p hp ↦ (h₁ m hm p hp).trans (min_le_right _ _))
      hc₂.le (Finset.mem_coe.2 hx) hΓ₁ hΓ₂).trans_lt (key _ (sq_nonneg _))

end LargeField

end LatticeGauge

/-- info:
'LatticeGauge.norm_coe_pathHolonomy_sub_le_of_isPlaquetteBoundOver' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.norm_coe_pathHolonomy_sub_le_of_isPlaquetteBoundOver

/-- info:
'LatticeGauge.LargeField.exists_isDomainRelativeAxial_of_isPlaquetteBoundOver' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_isDomainRelativeAxial_of_isPlaquetteBoundOver

/-- info:
'LatticeGauge.coe_relativeContourVariable_gaugeTransform_eq_mul_mul_star' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.coe_relativeContourVariable_gaugeTransform_eq_mul_mul_star

/-- info:
'LatticeGauge.exists_eq_of_isExpBarycenter_relativeContourVariable' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.exists_eq_of_isExpBarycenter_relativeContourVariable

/-- info:
'LatticeGauge.LargeField.exists_eq_towerLift_of_relativeAxialGauge_of_covariant' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_eq_towerLift_of_relativeAxialGauge_of_covariant

/-- info:
'LatticeGauge.LargeField.exists_eq_of_isDomainRelativeAxial' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_eq_of_isDomainRelativeAxial

/-- info:
'LatticeGauge.LargeField.exists_unique_isDomainRelativeAxial_of_isPlaquetteBoundOver' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.LargeField.exists_unique_isDomainRelativeAxial_of_isPlaquetteBoundOver
