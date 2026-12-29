/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.MultiscaleLineRightInverse
public import GibbsMeasure.Model.LatticeGauge.MultiscaleOneFormGreen

/-!
# Dirichlet support and energy of the native mixed line lift

Research reconstruction rs58 §4. The existing lift profiles touch their chosen
layer block. Positive-layer columns therefore touch the outer domain, while
level-zero columns are single bonds. These support identities apply on every
periodic volume and require no additional boundary collar. The retained-data linear
map is the restriction of `lineLift` after zero padding; its moments and half-curl
energy retain the native constants. Applying the existing local Landau gauge
fixer preserves support, moments and curl, and gives the full Dirichlet energy
with constant `4 oneFormLiftConst(d) + a`. REG-X still owes corrected nonflat
projection compression and the mixed propagator endpoints.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Multiscale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} [NeZero n]
  {L k : ℕ} {Ω : ℕ → Finset (ι → ZMod n)} {S T : Finset (ι → ZMod n)}

omit [NeZero n] in
/-- Every positive-level retained bond touches the outer domain containing `Ω₁`. -/
theorem IsLevelBond.meets_of_pos (hgeom : IsMultiscaleGeometry L k Ω)
    (hS : Ω 1 ⊆ S) {j : ℕ} (hj : 0 < j) {y : ι → ZMod n} {μ : ι}
    (hb : IsLevelBond T L k Ω j y μ) :
    y ∈ S ∨ y + (L ^ j) • (Pi.single μ 1 : ι → ZMod n) ∈ S := by
  rcases hb.2.2.2.1 with h | h
  · exact Or.inl (hS (mem_of_le_layer hgeom.nested le_rfl (by omega)))
  · exact Or.inr (hS (mem_of_le_layer hgeom.nested le_rfl (by omega)))

/-- A nonzero profile touches its own layer at one endpoint of its fine bond. -/
theorem layer_eq_or_layer_eq_of_liftProfile_ne_zero
    (hgeom : IsMultiscaleGeometry L k Ω) (c : LevelBond T L k Ω)
    {μ : ι} {x : ι → ZMod n} (hx : liftProfile L k Ω c μ x ≠ 0) :
    layer k Ω x = c.1.1.1 ∨ layer k Ω (x + Pi.single μ 1) = c.1.1.1 := by
  have hμ : μ = c.1.2 := by
    by_contra h
    exact hx (liftProfile_of_ne c h x)
  subst hμ
  have hw : liftWeight L k Ω c.1.1.1 c.1.1.2 c.1.2 x ≠ 0 := by
    rwa [liftProfile_self] at hx
  have hjk : (c.1.1.1 : ℕ) ≤ k := Nat.le_of_lt_succ c.1.1.1.2
  have hLn := (pow_dvd_pow L hjk).trans hgeom.pow_dvd
  by_cases hl : layer k Ω c.1.1.2 = c.1.1.1
  · apply Or.inl
    apply layer_of_blockCorner_eq_of_isLevelBond hgeom hjk c.2
    rw [ite_eq_left hl]
    exact blockCorner_of_liftWeight_ne_zero_of_layer_eq hgeom.one_le hLn c.2.1 hl hw
  · apply Or.inr
    apply layer_of_blockCorner_eq_of_isLevelBond hgeom hjk c.2
    rw [ite_eq_right hl]
    exact blockCorner_add_single_of_liftWeight_ne_zero_of_layer_ne hgeom.one_le hLn
      (two_mul_le_of_isLevelBond hgeom hjk c.2 hl) c.2.1 hl hw

/-- A level-zero profile is supported at the base of its own fine bond. -/
theorem eq_base_of_liftProfile_ne_zero_of_level_zero
    (hgeom : IsMultiscaleGeometry L k Ω) (c : LevelBond T L k Ω)
    (hc : (c.1.1.1 : ℕ) = 0) {μ : ι} {x : ι → ZMod n}
    (hx : liftProfile L k Ω c μ x ≠ 0) : x = c.1.1.2 := by
  have hμ : μ = c.1.2 := by
    by_contra h
    exact hx (liftProfile_of_ne c h x)
  subst hμ
  have hl : layer k Ω c.1.1.2 = c.1.1.1 :=
    Nat.le_antisymm (c.2.2.1 _ c.2.1) (by omega)
  have hw : liftWeight L k Ω c.1.1.1 c.1.1.2 c.1.2 x ≠ 0 := by
    rwa [liftProfile_self] at hx
  have hLn := (pow_dvd_pow L (Nat.le_of_lt_succ c.1.1.1.2)).trans hgeom.pow_dvd
  have h := blockCorner_of_liftWeight_ne_zero_of_layer_eq hgeom.one_le hLn c.2.1 hl hw
  rw [hc] at h
  have he : blockCorner L 0 x = x := by
    ext ν
    simp [blockCorner]
  exact he.symm.trans h

variable {κ : Type*}

/-- The uncorrected native lift preserves Dirichlet support. Only omitted
level-zero data must vanish; positive-level columns already touch `Ω₁`. -/
theorem euclideanField_liftMap_eq_zero_of_not_mem
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S)
    (b : LevelBond T L k Ω → EuclideanSpace ℂ κ)
    (hb : ∀ c, (c.1.1.1 : ℕ) = 0 → c.1.1.2 ∉ S →
      c.1.1.2 + Pi.single c.1.2 1 ∉ S → b c = 0)
    {x : ι → ZMod n} {μ : ι} (hx : x ∉ S) (ht : x + Pi.single μ 1 ∉ S) :
    euclideanField (liftMap T L k Ω b) (x, μ) = 0 := by
  rw [euclideanField_liftMap]
  refine sum_eq_zero fun c _ ↦ ?_
  by_cases hp : liftProfile L k Ω c μ x = 0
  · rw [hp, zero_smul]
  have hμ : μ = c.1.2 := by
    by_contra h
    exact hp (liftProfile_of_ne c h x)
  by_cases hc : (c.1.1.1 : ℕ) = 0
  · have he := eq_base_of_liftProfile_ne_zero_of_level_zero hgeom c hc hp
    rw [hb c hc (he ▸ hx) (by simpa [he, hμ] using ht), smul_zero]
  · rcases layer_eq_or_layer_eq_of_liftProfile_ne_zero hgeom c hp with h | h
    · exact (hx (hS (mem_of_le_layer hgeom.nested le_rfl (by omega)))).elim
    · exact (ht (hS (mem_of_le_layer hgeom.nested le_rfl (by omega)))).elim

variable [Fintype κ]

/-- The flat zero-step line sum reads the fine bond itself. -/
theorem levelLineSum_one_zero (o : List ι) (L : ℕ)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) (y : ι → ZMod n) (μ : ι) :
    levelLineSum o L 0 1 v y μ = euclideanField v (y, μ) := by
  have hc : ∀ x : ι → ZMod n, blockCorner L 0 x = x := by
    intro x
    ext ν
    simp [blockCorner]
  simp [levelLineSum, hc, blockTransport, axialWord, lineTransport_zero, sum_filter]

/-- The native nilpotent defect preserves vanishing on omitted zero-step rows. -/
theorem liftDefect_apply_eq_zero_of_not_mem
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι)
    (b : LevelBond T L k Ω → EuclideanSpace ℂ κ)
    (hb : ∀ c, (c.1.1.1 : ℕ) = 0 → c.1.1.2 ∉ S →
      c.1.1.2 + Pi.single c.1.2 1 ∉ S → b c = 0)
    (c : LevelBond T L k Ω) (hc : (c.1.1.1 : ℕ) = 0)
    (hx : c.1.1.2 ∉ S) (ht : c.1.1.2 + Pi.single c.1.2 1 ∉ S) :
    liftDefect T o L k Ω b c = 0 := by
  rw [liftDefect_apply, hc, levelLineSum_one_zero,
    euclideanField_liftMap_eq_zero_of_not_mem hgeom hS b hb hx ht, hb c hc hx ht]
  simp

/-- The finite Neumann correction preserves all omitted zero-step rows. -/
theorem liftDefect_pow_apply_eq_zero_of_not_mem
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι)
    (b : LevelBond T L k Ω → EuclideanSpace ℂ κ)
    (hb : ∀ c, (c.1.1.1 : ℕ) = 0 → c.1.1.2 ∉ S →
      c.1.1.2 + Pi.single c.1.2 1 ∉ S → b c = 0) (r : ℕ)
    (c : LevelBond T L k Ω) (hc : (c.1.1.1 : ℕ) = 0)
    (hx : c.1.1.2 ∉ S) (ht : c.1.1.2 + Pi.single c.1.2 1 ∉ S) :
    ((liftDefect T o L k Ω) ^ r) b c = 0 := by
  induction r generalizing c with
  | zero => exact hb c hc hx ht
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    exact liftDefect_apply_eq_zero_of_not_mem hgeom hS o _
      (fun c hc hx ht ↦ ih c hc hx ht) c hc hx ht

/-- The actual finite raw lift has Dirichlet support on every periodic volume. -/
theorem euclideanField_liftRaw_eq_zero_of_not_mem
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι)
    (b : LevelBond T L k Ω → EuclideanSpace ℂ κ)
    (hb : ∀ c, (c.1.1.1 : ℕ) = 0 → c.1.1.2 ∉ S →
      c.1.1.2 + Pi.single c.1.2 1 ∉ S → b c = 0)
    {x : ι → ZMod n} {μ : ι} (hx : x ∉ S) (ht : x + Pi.single μ 1 ∉ S) :
    euclideanField (liftRaw T o L k Ω b) (x, μ) = 0 := by
  apply euclideanField_liftMap_eq_zero_of_not_mem hgeom hS _ _ hx ht
  intro c hc hx ht
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply]
  exact sum_eq_zero fun r _ ↦ by
    rw [liftDefect_pow_apply_eq_zero_of_not_mem hgeom hS o b hb r c hc hx ht, smul_zero]

variable [DecidableEq κ]

/-- A zero-step cell forces the corresponding coordinate of a kernel element
of the actual flat scalar average to vanish. -/
theorem euclideanField_eq_zero_of_averageOn_univ_layerCellSumMatrix_one_eq_zero
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (l : {x : (ι → ZMod n) × κ // x.1 ∈ (univ : Finset (ι → ZMod n))} → ℂ)
    (hl : averageOn univ L k Ω
      (layerCellSumMatrix o L k Ω
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ))) *ᵥ l = 0)
    {x : ι → ZMod n} (hx : layer k Ω x = 0) :
    euclideanField (fun y ↦ l ⟨y, mem_univ y.1⟩) x = 0 := by
  ext i
  exact apply_eq_zero_of_averageOn_univ_layerCellSumMatrix_eq_zero hgeom o 1 l hl hx i

/-- The actual flat Landau gauge function vanishes at every layer-zero site. -/
theorem euclideanField_multiscaleLandauGauge_eq_zero_of_layer_zero [Nonempty ι]
    (hgeom : IsMultiscaleGeometry L k Ω) (o : List ι)
    (v : ((ι → ZMod n) × ι) × κ → ℂ) {x : ι → ZMod n} (hx : layer k Ω x = 0) :
    euclideanField (fun y ↦ (multiscaleLandauGauge univ L k Ω 1
      (layerCellSumMatrix o L k Ω 1) 1 *ᵥ v) ⟨y, mem_univ y.1⟩) x = 0 := by
  have hB := isUnit_multiscaleOperatorOn_layerCellSumMatrix_one (κ := κ) hgeom o
  have hl := (multiscaleLandauGauge_mulVec_spec hgeom
    (fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h) univ (fun _ _ ↦ mem_univ _) hB
    (isUnit_cornerGreenSq_layerCellSumMatrix univ hB) v).1
  exact euclideanField_eq_zero_of_averageOn_univ_layerCellSumMatrix_one_eq_zero
    hgeom o _ hl hx

/-- The full native gauge-fixed line lift has Dirichlet support. Its actual
Landau correction vanishes on bonds whose two endpoints are outside `S`. -/
theorem euclideanField_lineLift_eq_zero_of_not_mem
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι)
    (b : LevelBond (univ : Finset (ι → ZMod n)) L k Ω → EuclideanSpace ℂ κ)
    (hb : ∀ c, (c.1.1.1 : ℕ) = 0 → c.1.1.2 ∉ S →
      c.1.1.2 + Pi.single c.1.2 1 ∉ S → b c = 0)
    {x : ι → ZMod n} {μ : ι} (hx : x ∉ S) (ht : x + Pi.single μ 1 ∉ S) :
    euclideanField (lineLift o L k Ω b) (x, μ) = 0 := by
  have : Nonempty ι := ⟨μ⟩
  have hzero : ∀ y ∉ S, layer k Ω y = 0 := by
    intro y hy
    by_contra h
    exact hy (hS (mem_of_le_layer hgeom.nested le_rfl (by omega)))
  rw [lineLift_apply, euclideanField_sub,
    euclideanField_liftRaw_eq_zero_of_not_mem hgeom hS o b hb hx ht,
    submatrix_mulVec_univ, euclideanField_torusDiffMatrix_one_mulVec,
    euclideanField_multiscaleLandauGauge_eq_zero_of_layer_zero hgeom o _ (hzero _ ht),
    euclideanField_multiscaleLandauGauge_eq_zero_of_layer_zero hgeom o _ (hzero _ hx)]
  simp

/-- The native mixed lift accepts exactly the retained Dirichlet data. It is
linear, supported on all bonds meeting `S`, has the exact line-sum moments,
and retains the periodic Landau gauge and the printed half-curl energy bound.
The full energy after local gauge fixing is proved by
`exists_levelLineSum_dirichlet_rightInverse_energy_le`. Identifying this
periodic map with that local map still needs the REG-X projection compression. -/
theorem exists_lineLift_dirichlet_support_moments_energy (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι) {ϱ : ℝ}
    (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ)) :
    ∃ J : (LevelBond S L k Ω → EuclideanSpace ℂ κ) →ₗ[ℂ]
        (((ι → ZMod n) × ι) × κ → ℂ),
      (∀ b x μ, x ∉ S → x + Pi.single μ 1 ∉ S → euclideanField (J b) (x, μ) = 0) ∧
      (∀ b (c : LevelBond S L k Ω),
        levelLineSum o L c.1.1.1 1 (J b) c.1.1.2 c.1.2 =
          liftMoment (ι := ι) L c.1.1.1 • b c) ∧
      (∀ b, IsLandauGauge univ L k Ω 1 (layerCellSumMatrix o L k Ω 1) 1 (J b)) ∧
      (∀ b, (1 / 2) * ∑ p, ‖(covariantCurlMatrix (Pi.single · 1)
          (1 : LatticeLink (ι → ZMod n) ι →
            unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *ᵥ J b) p‖ ^ 2 ≤
        4 * oneFormLiftConst (Fintype.card ι) *
          ∑ c, ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b c‖ ^ 2) := by
  let e : LevelBond S L k Ω ↪ LevelBond (univ : Finset (ι → ZMod n)) L k Ω :=
    { toFun c := ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, Or.inl (mem_univ _)⟩
      inj' := fun _ _ h ↦ Subtype.ext (congrArg
        (fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦ c.1) h) }
  let E : (LevelBond S L k Ω → EuclideanSpace ℂ κ) →ₗ[ℂ]
      (LevelBond (univ : Finset (ι → ZMod n)) L k Ω → EuclideanSpace ℂ κ) :=
    { toFun b c := if h : IsLevelBond S L k Ω c.1.1.1 c.1.1.2 c.1.2 then b ⟨c.1, h⟩ else 0
      map_add' b b' := by funext c; dsimp; split_ifs <;> simp
      map_smul' a b := by funext c; dsimp; split_ifs <;> simp }
  have hE (b : LevelBond S L k Ω → EuclideanSpace ℂ κ) (c : LevelBond S L k Ω) :
      E b (e c) = b c := by
    change (if h : IsLevelBond S L k Ω c.1.1.1 c.1.1.2 c.1.2 then b ⟨c.1, h⟩ else 0) = b c
    exact dite_eq_left c.2
  have hzero (b : LevelBond S L k Ω → EuclideanSpace ℂ κ)
      (c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω) (hc : (c.1.1.1 : ℕ) = 0)
      (hx : c.1.1.2 ∉ S) (ht : c.1.1.2 + Pi.single c.1.2 1 ∉ S) : E b c = 0 := by
    have hn : ¬ IsLevelBond S L k Ω c.1.1.1 c.1.1.2 c.1.2 := by
      intro h
      have hh : c.1.1.2 ∈ S ∨ c.1.1.2 + Pi.single c.1.2 1 ∈ S := by
        simpa only [hc, pow_zero, one_smul] using h.2.2.2.2
      exact hh.elim hx ht
    simp [E, hn]
  have hsum (b : LevelBond S L k Ω → EuclideanSpace ℂ κ) :
      ∑ c, ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * ‖E b c‖ ^ 2 =
        ∑ c, ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b c‖ ^ 2 := by
    let C := univ.filter fun c : LevelBond (univ : Finset (ι → ZMod n)) L k Ω ↦
      IsLevelBond S L k Ω c.1.1.1 c.1.1.2 c.1.2
    have hr : ∑ c ∈ C, ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * ‖E b c‖ ^ 2 =
        ∑ c, ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * ‖E b c‖ ^ 2 := by
      apply sum_subset (subset_univ C)
      intro c _ hc
      have hn : ¬ IsLevelBond S L k Ω c.1.1.1 c.1.1.2 c.1.2 := by simpa [C] using hc
      simp [E, hn]
    rw [← hr]
    symm
    apply sum_bij (fun c _ ↦ e c)
    · intro c _
      apply mem_filter.2
      exact ⟨mem_univ _, c.2⟩
    · intro c _ d _ h
      exact e.injective h
    · intro d hd
      exact ⟨⟨d.1, (mem_filter.1 hd).2⟩, mem_univ _, rfl⟩
    · intro c _
      rw [hE]
      rfl
  refine ⟨lineLift o L k Ω ∘ₗ E, ?_, ?_, ?_, ?_⟩
  · intro b x μ hx ht
    exact euclideanField_lineLift_eq_zero_of_not_mem hgeom hS o (E b) (hzero b) hx ht
  · intro b c
    have h := levelLineSum_one_lineLift hgeom o (E b) (e c)
    rw [hE] at h
    dsimp only [e] at h
    exact h
  · intro b
    exact isLandauGauge_lineLift hgeom o (E b)
  · intro b
    rw [LinearMap.comp_apply, covariantCurlMatrix_one_mulVec_lineLift]
    simpa only [hsum] using
      sum_norm_covariantCurlMatrix_one_mulVec_liftRaw_sq_le hL hgeom o hϱ hsep (E b)

/-- The full flat mixed Dirichlet energy lift, research reconstruction rs58
(4.3). The map has the native line-sum moments and local Landau gauge, on all
bonds meeting `S`, with constant `4 oneFormLiftConst(d) + a`. The scalar and
squared-Gram inverses are discharged on `S`; no projection compression or
extra boundary collar is assumed. -/
theorem exists_levelLineSum_dirichlet_rightInverse_energy_le [Nonempty ι] (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι) {ϱ a : ℝ}
    (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (ha : 0 < a) :
    ∃ J : (LevelBond S L k Ω → EuclideanSpace ℂ κ) →ₗ[ℂ]
        (((ι → ZMod n) × ι) × κ → ℂ),
      (∀ b x μ, x ∉ S → x + Pi.single μ 1 ∉ S → euclideanField (J b) (x, μ) = 0) ∧
      (∀ b (c : LevelBond S L k Ω),
        levelLineSum o L c.1.1.1 1 (J b) c.1.1.2 c.1.2 =
          liftMoment (ι := ι) L c.1.1.1 • b c) ∧
      (∀ b, IsLandauGauge S L k Ω 1 (layerCellSumMatrix o L k Ω 1) a (J b)) ∧
      (∀ b, RCLike.re (star (fun i : BondOn S κ ↦ J b i.1) ⬝ᵥ
          (multiscaleOneFormOperator S L k Ω 1 (layerCellSumMatrix o L k Ω 1)
            (levelLineSumMatrix S o L k Ω 1) a *ᵥ (fun i ↦ J b i.1))) ≤
        (4 * oneFormLiftConst (Fintype.card ι) + a) *
          ∑ c, ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b c‖ ^ 2) := by
  obtain ⟨J, hJs, hJm, -, hJe⟩ :=
    exists_lineLift_dirichlet_support_moments_energy (κ := κ) hL hgeom hS o hϱ hsep
  let F := Matrix.mulVecLin (1 - (torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val *
    multiscaleLandauGauge S L k Ω 1 (layerCellSumMatrix o L k Ω 1) a) ∘ₗ J
  have hF b : F b = J b - (torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val *ᵥ
      (multiscaleLandauGauge S L k Ω 1 (layerCellSumMatrix o L k Ω 1) a *ᵥ J b) := by
    change (1 - (torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val *
      multiscaleLandauGauge S L k Ω 1 (layerCellSumMatrix o L k Ω 1) a) *ᵥ J b = _
    rw [sub_mulVec, one_mulVec, mulVec_mulVec]
  have hB := isUnit_multiscaleOperatorOn_layerCellSumMatrix_one_of_pos (κ := κ) hgeom o S ha
  have hK := isUnit_cornerGreenSq_layerCellSumMatrix S hB
  have hP := isStarProjection_multiscaleLandauProjection S hK
  have hFs b x μ (hx : x ∉ S) (ht : x + Pi.single μ 1 ∉ S) :
      euclideanField (F b) (x, μ) = 0 := by
    rw [hF, euclideanField_sub, hJs b x μ hx ht,
      euclideanField_torusDiffMatrix_submatrix_mulVec_eq_zero_of_not_mem 1 _ hx ht, sub_zero]
  have hFm b (c : LevelBond S L k Ω) :
      levelLineSum o L c.1.1.1 1 (F b) c.1.1.2 c.1.2 =
        liftMoment (ι := ι) L c.1.1.1 • b c := by
    have hQ := levelLineSumMatrix_one_mulVec_sub_multiscaleLandauGauge hgeom hS o ha (J b)
    rw [← hF] at hQ
    ext i
    have h := congrFun hQ (c, i)
    simpa only [levelLineSumMatrix_mulVec, hJm] using h
  have hFg b : IsLandauGauge S L k Ω 1 (layerCellSumMatrix o L k Ω 1) a (F b) := by
    rw [hF]
    exact isLandauGauge_sub_multiscaleLandauGauge_mulVec hgeom
      (fun _ _ h ↦ layerCellSumMatrix_apply_ne_zero h) S
      (fun x hx ↦ (mem_iff_layerCorner_mem_of_subset hgeom hS x).1 hx) hB hK _
  have hFc b : covariantCurlMatrix (Pi.single · 1)
      (1 : LatticeLink (ι → ZMod n) ι →
        unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)) *ᵥ F b =
      covariantCurlMatrix (Pi.single · 1) 1 *ᵥ J b := by
    rw [hF, mulVec_sub, submatrix_id_mulVec_eq_mulVec_extend Subtype.val_injective,
      covariantCurlMatrix_one_mulVec_torusDiffMatrix_one_mulVec, sub_zero]
  refine ⟨F, hFs, hFm, hFg, fun b ↦ ?_⟩
  have he : Function.extend Subtype.val (fun i : BondOn S κ ↦ F b i.1) 0 = F b := by
    funext y
    by_cases hy : y.1.1 ∈ S ∨ y.1.1 + Pi.single y.1.2 1 ∈ S
    · exact Subtype.val_injective.extend_apply _ _ ⟨y, hy⟩
    · rw [Function.extend_apply' _ _ _ fun ⟨z, hz⟩ ↦ hy (hz ▸ z.2)]
      exact (congrArg (fun v : EuclideanSpace ℂ κ ↦ v y.2)
        (hFs b y.1.1 y.1.2 (fun h ↦ hy (Or.inl h)) (fun h ↦ hy (Or.inr h)))).symm
  rw [multiscaleOneFormOperator, star_dotProduct_submatrix_mulVec Subtype.val_injective, he]
  refine (le_of_eq (re_star_dotProduct_half_gaugeFixed_mulVec
      ((torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val)
      (covariantCurlMatrix (Pi.single · 1)
        (1 : LatticeLink (ι → ZMod n) ι →
          unitary (EuclideanSpace ℂ κ →L[ℂ] EuclideanSpace ℂ κ)))
      (levelLineSumMatrix S o L k Ω 1)
      (fun r : LevelBond S L k Ω × κ ↦ levelBondWeight (Fintype.card ι) L r.1.1.1.1 a)
      hP.isSelfAdjoint hP.isIdempotentElem.eq (F b))).trans ?_
  have hR : multiscaleLandauProjection S L k Ω 1 (layerCellSumMatrix o L k Ω 1) a *ᵥ
      (((torusDiffMatrix (κ := κ) 1).submatrix id Subtype.val)ᴴ *ᵥ F b) = 0 := hFg b
  rw [hR, hFc]
  simp only [Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sum_const_zero, add_zero]
  have hQ : ∑ r : LevelBond S L k Ω × κ,
      levelBondWeight (Fintype.card ι) L r.1.1.1.1 a *
        ‖(levelLineSumMatrix S o L k Ω 1 *ᵥ F b) r‖ ^ 2 =
      a * ∑ c, ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b c‖ ^ 2 := by
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun c _ ↦ ?_
    have hm : (0 : ℝ) < (L : ℝ) ^ (c.1.1.1 : ℕ) :=
      pow_pos (by exact_mod_cast hgeom.one_le) _
    rw [EuclideanSpace.norm_sq_eq, mul_sum, mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [levelLineSumMatrix_mulVec]
    dsimp only
    rw [hFm]
    simp only [liftMoment, PiLp.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, levelBondWeight]
    rw [abs_of_pos (pow_pos hm _)]
    field_simp
    ring
  rw [hQ]
  have h := hJe b
  linarith

/-- Mean-normalized physical form of the flat mixed Dirichlet lift,
research reconstruction rs58 (4.4). The physical pairing and operator contribute
`η^d / η²`; the coarse volume is `(η m_c)^d`. The lift exists at every
positive mesh, with the printed dimension-only lift constant. -/
theorem exists_lineMean_dirichlet_rightInverse_physical_energy_le [Nonempty ι] (hL : 2 ≤ L)
    (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι) {ϱ a : ℝ}
    (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod n))).dist x y : ℝ))
    (ha : 0 < a) {η : ℝ} (hη : 0 < η) :
    ∃ V : (LevelBond S L k Ω → EuclideanSpace ℂ κ) →ₗ[ℂ]
        (((ι → ZMod n) × ι) × κ → ℂ),
      (∀ b x μ, x ∉ S → x + Pi.single μ 1 ∉ S → euclideanField (V b) (x, μ) = 0) ∧
      (∀ b (c : LevelBond S L k Ω),
        ((((L : ℂ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹) •
          levelLineSum o L c.1.1.1 1 (V b) c.1.1.2 c.1.2 = b c) ∧
      (∀ b, IsLandauGauge S L k Ω 1 (layerCellSumMatrix o L k Ω 1) a (V b)) ∧
      (∀ b : LevelBond S L k Ω → EuclideanSpace ℂ κ,
        η ^ Fintype.card ι / η ^ 2 *
          RCLike.re (star (fun i : BondOn S κ ↦
              V (fun c ↦ ((η : ℂ) * (L : ℂ) ^ (c.1.1.1 : ℕ)) • b c) i.1) ⬝ᵥ
            (multiscaleOneFormOperator S L k Ω 1 (layerCellSumMatrix o L k Ω 1)
              (levelLineSumMatrix S o L k Ω 1) a *ᵥ
                (fun i ↦ V (fun c ↦ ((η : ℂ) * (L : ℂ) ^ (c.1.1.1 : ℕ)) • b c) i.1))) ≤
          (4 * oneFormLiftConst (Fintype.card ι) + a) *
            ∑ c, (η * (L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b c‖ ^ 2) := by
  have hscale (A : Matrix (BondOn S κ) (BondOn S κ) ℂ) (v : BondOn S κ → ℂ) (r : ℝ) :
      RCLike.re (star ((r : ℂ) • v) ⬝ᵥ (A *ᵥ ((r : ℂ) • v))) =
        r * (r * RCLike.re (star v ⬝ᵥ (A *ᵥ v))) := by
    rw [mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul]
    simp only [RCLike.star_def, Complex.conj_ofReal, smul_eq_mul]
    change ((r : ℂ) * ((r : ℂ) * (star v ⬝ᵥ (A *ᵥ v)))).re =
      r * (r * (star v ⬝ᵥ (A *ᵥ v)).re)
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hmesh (E : ℝ) : η ^ Fintype.card ι / η ^ 2 * (η * (η * E)) =
      η ^ Fintype.card ι * E := by
    calc _ = (η ^ Fintype.card ι / η ^ 2 * η ^ 2) * E := by ring
      _ = _ := by rw [div_mul_cancel₀ _ (pow_ne_zero _ hη.ne')]
  obtain ⟨J, hJs, hJm, hJg, hJe⟩ :=
    exists_levelLineSum_dirichlet_rightInverse_energy_le (κ := κ) hL hgeom hS o hϱ hsep ha
  let M : (LevelBond S L k Ω → EuclideanSpace ℂ κ) →ₗ[ℂ]
      (LevelBond S L k Ω → EuclideanSpace ℂ κ) :=
    { toFun b c := ((L : ℂ) ^ (c.1.1.1 : ℕ))⁻¹ • b c
      map_add' b d := by funext c; exact smul_add _ _ _
      map_smul' r b := by
        funext c
        simp only [Pi.smul_apply, RingHom.id_apply]
        exact smul_comm _ _ _ }
  have hm (c : LevelBond S L k Ω) : (L : ℂ) ^ (c.1.1.1 : ℕ) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (lt_of_lt_of_le zero_lt_two hL).ne')
  refine ⟨J ∘ₗ M, fun b ↦ hJs (M b), ?_, fun b ↦ hJg (M b), ?_⟩
  · intro b c
    rw [LinearMap.comp_apply, hJm]
    change _ • (_ • (((L : ℂ) ^ (c.1.1.1 : ℕ))⁻¹ • b c)) = b c
    simp only [liftMoment, Complex.ofReal_pow, Complex.ofReal_natCast, smul_smul]
    have he : (((L : ℂ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹ *
        (((L : ℂ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 2) *
          ((L : ℂ) ^ (c.1.1.1 : ℕ))⁻¹) = 1 := by
      rw [pow_succ ((L : ℂ) ^ (c.1.1.1 : ℕ)) (Fintype.card ι + 1),
        mul_assoc, mul_inv_cancel₀ (hm c), mul_one,
        inv_mul_cancel₀ (pow_ne_zero _ (hm c))]
    rw [he, one_smul]
  · intro b
    have hscaled : (J ∘ₗ M) (fun c ↦ ((η : ℂ) * (L : ℂ) ^ (c.1.1.1 : ℕ)) • b c) =
        (η : ℂ) • J b := by
      rw [LinearMap.comp_apply, ← map_smul]
      congr 1
      funext c
      dsimp only [M, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply]
      rw [smul_smul, mul_left_comm, inv_mul_cancel₀ (hm c), mul_one]
    have hf : (fun i : BondOn S κ ↦
        (J ∘ₗ M) (fun c ↦ ((η : ℂ) * (L : ℂ) ^ (c.1.1.1 : ℕ)) • b c) i.1) =
        (η : ℂ) • (fun i : BondOn S κ ↦ J b i.1) := by
      rw [hscaled]
      rfl
    rw [hf, hscale]
    calc η ^ Fintype.card ι / η ^ 2 *
          (η * (η * RCLike.re (star (fun i : BondOn S κ ↦ J b i.1) ⬝ᵥ
            (multiscaleOneFormOperator S L k Ω 1 (layerCellSumMatrix o L k Ω 1)
              (levelLineSumMatrix S o L k Ω 1) a *ᵥ fun i ↦ J b i.1)))) =
        η ^ Fintype.card ι * RCLike.re (star (fun i : BondOn S κ ↦ J b i.1) ⬝ᵥ
          (multiscaleOneFormOperator S L k Ω 1 (layerCellSumMatrix o L k Ω 1)
            (levelLineSumMatrix S o L k Ω 1) a *ᵥ fun i ↦ J b i.1)) := by
          exact hmesh _
      _ ≤ η ^ Fintype.card ι * ((4 * oneFormLiftConst (Fintype.card ι) + a) *
          ∑ c, ((L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b c‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hJe b) (pow_nonneg hη.le _)
      _ = _ := by simp only [mul_pow, mul_assoc, ← mul_sum]; ring

/-- The physical flat mixed energy lift with the actual scalar contour average,
for every contour choice. This specializes the preceding theorem using the
proved equality of the contour-average matrix and the flat axial cell sum;
the conclusion retains support, all mean moments, local Landau gauge and
the printed energy constant. The native `contourFamily` supplies a witness
of `IsContourChoice` via `isContourChoice_contourFamily`. -/
theorem exists_lineMean_dirichlet_rightInverse_physical_energy_le_gaugeAverageKernel
    {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]
    {L N K k : ℕ} [NeZero L] [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {S : Finset (ι → ZMod (towerSize L N K))}
    (hL : 2 ≤ L) (hgeom : IsMultiscaleGeometry L k Ω) (hS : Ω 1 ⊆ S) (o : List ι)
    {F : (ι → ℤ) → Finset (List (ι × Bool))} (hF : IsContourChoice F) {ϱ a η : ℝ}
    (hϱ : 2 * Fintype.card ι * L + 2 < ϱ)
    (hsep : ∀ j, 1 ≤ j → j < k → ∀ x ∉ Ω j, ∀ y ∈ Ω (j + 1),
      ϱ * (L : ℝ) ^ j < ((SimpleGraph.addCayley
        (Set.range fun μ : ι ↦ (Pi.single μ 1 : ι → ZMod (towerSize L N K)))).dist x y : ℝ))
    (ha : 0 < a) (hη : 0 < η) :
    ∃ V : (LevelBond S L k Ω → EuclideanSpace ℂ κ) →ₗ[ℂ]
        (((ι → ZMod (towerSize L N K)) × ι) × κ → ℂ),
      (∀ b x μ, x ∉ S → x + Pi.single μ 1 ∉ S → euclideanField (V b) (x, μ) = 0) ∧
      (∀ b (c : LevelBond S L k Ω),
        ((((L : ℂ) ^ (c.1.1.1 : ℕ)) ^ (Fintype.card ι + 1))⁻¹) •
          levelLineSum o L c.1.1.1 1 (V b) c.1.1.2 c.1.2 = b c) ∧
      (∀ b, IsLandauGauge S L k Ω 1
        (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω 1)) a (V b)) ∧
      (∀ b : LevelBond S L k Ω → EuclideanSpace ℂ κ,
        η ^ Fintype.card ι / η ^ 2 *
          RCLike.re (star (fun i : BondOn S κ ↦
              V (fun c ↦ ((η : ℂ) * (L : ℂ) ^ (c.1.1.1 : ℕ)) • b c) i.1) ⬝ᵥ
            (multiscaleOneFormOperator S L k Ω 1
              (cellKernelMatrix L k Ω (gaugeAverageKernel L N K F k Ω 1))
              (levelLineSumMatrix S o L k Ω 1) a *ᵥ
                (fun i ↦ V (fun c ↦ ((η : ℂ) * (L : ℂ) ^ (c.1.1.1 : ℕ)) • b c) i.1))) ≤
          (4 * oneFormLiftConst (Fintype.card ι) + a) *
            ∑ c, (η * (L : ℝ) ^ (c.1.1.1 : ℕ)) ^ Fintype.card ι * ‖b c‖ ^ 2) := by
  rw [cellKernelMatrix_gaugeAverageKernel_one hF o k Ω]
  exact exists_lineMean_dirichlet_rightInverse_physical_energy_le hL hgeom hS o hϱ hsep ha hη

end LatticeGauge.Multiscale
