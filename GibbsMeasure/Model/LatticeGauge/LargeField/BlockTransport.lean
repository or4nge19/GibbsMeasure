/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BlockAverageClassLieMeanAnalytic
public import GibbsMeasure.Model.LatticeGauge.LargeField.ChartGaugeTransportInstances
public import GibbsMeasure.Model.LatticeGauge.LargeField.CriticalOrbitDomain
public import GibbsMeasure.Model.LatticeGauge.TowerLevelBound
public import GibbsMeasure.Model.LatticeGauge.GaugeFunctionAverage

/-!
# Block transports (`IsBlockTransport`)

The contour variables of a block average: for each torus `(ℤ/LM)^ι` and offset `q` of a block, a
finite list `𝒯 M q` of transports `(field) → (site) → SU(n)`, read at the site `y₀ + q` of the block
`z` (`y₀` its centre) as transports from the base point `β M z`. `IsBlockTransport L M₀ 𝒯 β` is a
READING of the properties used with an average of the transports along one contour (CMP 98 (52))
and of the averaged contour variable (CMP 109 (0.11)); none of its six fields is a bound.

## Main results

* `isBlockTransport_pathHolonomy`: the words of every contour choice, at the block centres; the
  contour family of CMP 109 (0.4) and one axial word are instances.
* `isBlockTransport_specialUnitaryContourLieMean`: the averaged contour variable (0.11).
* `IsBlockTransport.exists_apply_ne_one`, `not_isBlockTransport_one`: for `L ≥ 2` no member is the
  constant `1`.

The clause matching transports with the linear part of an average (CMP 98 (14), (125)) is
`IsBlockTransport.Normalises` (`LargeField.BlockTransportNormalises`). Not here: members at base
points other than the block centres.
-/

@[expose] public section

open Filter Topology NormedSpace
open scoped Matrix.Norms.L2Operator

namespace NormedSpace

/-- **A logarithm of an analytic family near `1`**: if `P` is analytic at `0` with `P 0 = 1`,
then `g = -i log P` (`localLog`) is analytic at `0`, `g 0 = 0`, and `P = exp (i g)` near `0`. -/
theorem exists_analyticAt_eventually_eq_exp_I_smul {E Y A : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [Fintype Y] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {P : E → Y → A} (hP : AnalyticAt ℂ P 0) (h0 : P 0 = 1) :
    ∃ g : E → Y → A, g 0 = 0 ∧ AnalyticAt ℂ g 0 ∧
      ∀ᶠ Z in 𝓝 0, ∀ y, P Z y = exp (Complex.I • g Z y) := by
  have hPy (y : Y) : AnalyticAt ℂ (fun Z ↦ P Z y) 0 := analyticAt_pi_iff.1 hP y
  refine ⟨fun Z y ↦ -(Complex.I • localLog ℂ A (P Z y)), ?_, ?_, ?_⟩
  · funext y
    simp [h0, (localLog_spec ℂ A).2.1]
  · refine analyticAt_pi_iff.2 fun y ↦ ?_
    have hl : AnalyticAt ℂ (fun Z ↦ localLog ℂ A (P Z y)) 0 := by
      refine AnalyticAt.comp (f := fun Z ↦ P Z y) ?_ (hPy y)
      simp only [h0, Pi.one_apply]
      exact (localLog_spec ℂ A).1
    exact hl.fun_const_smul.fun_neg
  · refine Filter.eventually_all.2 fun y ↦ ?_
    have hy : Tendsto (fun Z ↦ P Z y) (𝓝 0) (𝓝 1) := by
      simpa only [h0, Pi.one_apply] using (hPy y).continuousAt.tendsto
    filter_upwards [hy.eventually (localLog_spec ℂ A).2.2.2.2] with Z hZ
    rw [smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg, hZ]

end NormedSpace

namespace LatticeGauge

/-! ### The predicate -/

section Class

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

/-- `IsBlockTransport L M₀ 𝒯 β`: `𝒯 M q` lists the transports from the base point `β M z` of a
block to its site at offset `q` from the centre; a READING (see the module docstring). -/
structure IsBlockTransport (L M₀ : ℕ) [NeZero L]
    (𝒯 : (M : ℕ) → (ι → ℤ) → List ((LatticeLink (ι → ZMod (L * M)) ι →
      Matrix.specialUnitaryGroup n ℂ) → (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ))
    (β : (M : ℕ) → (ι → ZMod M) → ι → ZMod (L * M) := torusBlockCenter L) : Prop where
  /-- Every offset of a block has a transport. -/
  ne_nil : ∀ (M : ℕ) (q : ι → ℤ), q ∈ blockOffsets L → 𝒯 M q ≠ []
  /-- The transport from the base point of a block to itself is `1`. -/
  map_base : ∀ (M : ℕ) [NeZero M] (q : ι → ℤ), q ∈ blockOffsets L → ∀ (z : ι → ZMod M),
    torusBlockCenter L M z + (fun ν ↦ (q ν : ZMod (L * M))) = β M z →
      ∀ S ∈ 𝒯 M q, ∀ V, S V (β M z) = 1
  /-- Two-sided gauge covariance (CMP 109 (0.6) at (0.11)). -/
  gaugeTransform : ∀ (M : ℕ) [NeZero M], ∀ q ∈ blockOffsets L, ∀ S ∈ 𝒯 M q,
    ∀ (u : (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ)
      (V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) (z : ι → ZMod M),
    S (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u V)
        (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) =
      u (β M z) * S V (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) *
        (u (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))))⁻¹
  /-- Locality: only the links with both end points in the block are read. -/
  congr : ∀ (M : ℕ) [NeZero M], ∀ q ∈ blockOffsets L, ∀ S ∈ 𝒯 M q,
    ∀ (V V' : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
      (z : ι → ZMod M),
    (∀ l : LatticeLink (ι → ZMod (L * M)) ι, torusBlockIndex L M l.site = z →
      torusBlockIndex L M (l.site + Pi.single l.dir 1) = z → V l = V' l) →
    S V (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) =
      S V' (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M)))
  /-- Same pull-back to `ℤ^ι` from the base points, same transports, position by position. -/
  pattern : ∀ (M M' : ℕ) [NeZero M] [NeZero M'], M₀ ≤ M → M₀ ≤ M' → ∀ q ∈ blockOffsets L,
    List.Forall₂ (fun (S : (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
        (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ)
        (S' : (LatticeLink (ι → ZMod (L * M')) ι → Matrix.specialUnitaryGroup n ℂ) →
          (ι → ZMod (L * M')) → Matrix.specialUnitaryGroup n ℂ) ↦
      ∀ (V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        (V' : LatticeLink (ι → ZMod (L * M')) ι → Matrix.specialUnitaryGroup n ℂ)
        (z : ι → ZMod M) (z' : ι → ZMod M'),
        (∀ l : LatticeLink (ι → ℤ) ι,
          V ⟨β M z + ZMod.torusCast (L * M) l.site, l.dir⟩ =
            V' ⟨β M' z' + ZMod.torusCast (L * M') l.site, l.dir⟩) →
        S V (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) =
          S' V' (torusBlockCenter L M' z' + fun ν ↦ (q ν : ZMod (L * M'))))
      (𝒯 M q) (𝒯 M' q)
  /-- Near `0` the transport of `exp (i Z)`, `Z` traceless Hermitian, is `exp (i g Z)`, `g`
  analytic at `0`, `g 0 = 0`. -/
  analytic : ∀ (M : ℕ) [NeZero M], M₀ ≤ M → ∀ q ∈ blockOffsets L, ∀ S ∈ 𝒯 M q,
    ∃ g : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)) → (ι → ZMod M) →
        Matrix n n ℂ,
      g 0 = 0 ∧ AnalyticAt ℂ g 0 ∧
      ∀ᶠ (Z : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))) in 𝓝 0,
        ∀ (hZ : fieldStar (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) = Z)
          (z : ι → ZMod M),
          ((S (specialUnitaryField Z hZ Z.2)
              (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) :
            Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) = exp (Complex.I • g Z z)

end Class

/-! ### Offsets of a block -/

section Offsets

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L : ℕ}

/-- For `L ≥ 2` the offset `-e_μ` is an offset of a block of side `L`. -/
theorem neg_single_mem_blockOffsets (hL : 2 ≤ L) (μ : ι) :
    -Pi.single μ (1 : ℤ) ∈ blockOffsets (ι := ι) L := by
  refine mem_blockOffsets.2 fun ν ↦ ?_
  rcases eq_or_ne ν μ with rfl | hν
  · simp only [Pi.neg_apply, Pi.single_eq_same]
    omega
  · simp only [Pi.neg_apply, Pi.single_eq_of_ne hν, neg_zero]
    omega

/-- A nonzero offset of a block moves the centre of the block. -/
theorem torusBlockCenter_add_ne_self [NeZero L] {M : ℕ} [NeZero M] (z : ι → ZMod M)
    {q : ι → ℤ} (hq : q ∈ blockOffsets L) (h0 : q ≠ 0) :
    torusBlockCenter L M z + (fun ν ↦ (q ν : ZMod (L * M))) ≠ torusBlockCenter L M z := by
  intro he
  have h := (torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z
    (mem_blockOffsets.1 hq)).2
  rw [he, torusBlockOffset_torusBlockCenter] at h
  exact h0 h.symm

end Offsets

/-! ### Consequences of the fields -/

namespace IsBlockTransport

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L M₀ : ℕ}
  {𝒯 : (M : ℕ) → (ι → ℤ) → List ((LatticeLink (ι → ZMod (L * M)) ι →
    Matrix.specialUnitaryGroup n ℂ) → (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ)}

/-- At the flat field a block transport is `1` (the field `analytic` at `Z = 0`). -/
theorem apply_one [NeZero L] (h : IsBlockTransport L M₀ 𝒯) {M : ℕ} [NeZero M] (hM : M₀ ≤ M)
    {q : ι → ℤ} (hq : q ∈ blockOffsets L)
    {S : (LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ) →
      (ι → ZMod (L * M)) → Matrix.specialUnitaryGroup n ℂ} (hS : S ∈ 𝒯 M q) (z : ι → ZMod M) :
    S 1 (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) = 1 := by
  obtain ⟨g, hg0, -, hev⟩ := h.analytic M hM q hq S hS
  have hZ : fieldStar ((0 : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))) :
      LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) =
      ((0 : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))) :
        LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) := by
    simp
  have hone : specialUnitaryField ((0 : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M))
      ι))) : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) hZ
        (0 : ↥(tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι))).2 = 1 :=
    funext fun l ↦ Subtype.ext (by simp)
  have h0 := hev.self_of_nhds hZ z
  rw [hone, hg0] at h0
  exact Subtype.ext (h0.trans (by simp))

/-- **A block transport is not constant**: for `L ≥ 2` and `g ≠ 1`, at the offset `-e_μ` the
transport of the pure-gauge field of `u = g` at that site of the block is `g⁻¹`. -/
theorem exists_apply_ne_one [NeZero L] (h : IsBlockTransport L M₀ 𝒯) (hL : 2 ≤ L) {M : ℕ}
    [NeZero M] (hM : M₀ ≤ M) (μ : ι) {g : Matrix.specialUnitaryGroup n ℂ} (hg : g ≠ 1) :
    ∃ q ∈ blockOffsets (ι := ι) L, ∃ S ∈ 𝒯 M q,
      ∃ (V : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        (z : ι → ZMod M), S V (torusBlockCenter L M z + fun ν ↦ (q ν : ZMod (L * M))) ≠ 1 := by
  have hq := neg_single_mem_blockOffsets (ι := ι) hL μ
  have hne := torusBlockCenter_add_ne_self (M := M) (0 : ι → ZMod M) hq fun h0 ↦ by
    simpa using congrFun h0 μ
  obtain ⟨S, hS⟩ := List.exists_mem_of_ne_nil _ (h.ne_nil M _ hq)
  refine ⟨_, hq, S, hS, LatticeGauge.gaugeTransform LatticeLink.site
    (LatticeLink.target (Pi.single · 1)) (fun x ↦ if x = torusBlockCenter L M 0 +
      fun ν ↦ ((-Pi.single μ (1 : ℤ) : ι → ℤ) ν : ZMod (L * M)) then g else 1) 1, 0, ?_⟩
  rw [h.gaugeTransform M _ hq S hS, h.apply_one hM hq hS]
  simp only [ite_eq_right hne.symm, mul_one, one_mul]
  exact inv_ne_one.2 hg

end IsBlockTransport

/-! ### Exclusion: the constant transport `1` -/

section Exclusion

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}

/-- The constant transport `1` is not a block transport when `L ≥ 2` and `SU(n)` is not trivial. -/
theorem not_isBlockTransport_one [NeZero L] (hL : 2 ≤ L) (M₀ : ℕ) (μ : ι)
    {g : Matrix.specialUnitaryGroup n ℂ} (hg : g ≠ 1) :
    ¬ IsBlockTransport L M₀ fun M (_ : ι → ℤ) ↦
      [fun (_ : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        (_ : ι → ZMod (L * M)) ↦ (1 : Matrix.specialUnitaryGroup n ℂ)] := by
  intro h
  obtain ⟨q, -, S, hS, V, z, hne⟩ := h.exists_apply_ne_one hL (M := M₀ + 1) (by omega) μ hg
  rw [List.mem_singleton] at hS
  subst hS
  exact hne rfl

end Exclusion

/-! ### The words of a contour choice are a block transport -/

section Words

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}

omit [Fintype ι] in
/-- The transports of the special unitary field `exp (i Z)` are those of `expField Z`. -/
theorem coe_pathHolonomy_specialUnitaryField {M : ℕ}
    (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (hZ : fieldStar Z = Z)
    (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)) (x : ι → ZMod (L * M))
    (w : List (ι × Bool)) :
    ((pathHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) x w :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
      ((pathHolonomy (Pi.single · 1) (expField Z) x w : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) := by
  rw [← Matrix.specialUnitaryGroup.coe_toUnitary
      (pathHolonomy (Pi.single · 1) (specialUnitaryField Z hZ htr) x w),
    ← pathHolonomy_toUnitaryField, toUnitaryField_specialUnitaryField,
    coe_pathHolonomy_unitaryField]

/-- **The words of a contour choice are a block transport** at the block centres, for every `M₀`:
the transports along the words of `F q` from the centre of the block (on `SU(n)` fields, the
transports of `exists_towerNewCoordOf_contours`). -/
theorem isBlockTransport_pathHolonomy [NeZero L] {F : (ι → ℤ) → Finset (List (ι × Bool))}
    (hF : IsContourChoice F) (M₀ : ℕ) :
    IsBlockTransport (n := n) L M₀ fun M q ↦ (F q).toList.map fun Γ
      (W : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
      (x : ι → ZMod (L * M)) ↦
        pathHolonomy (Pi.single · 1) W (torusBlockCenter L M (torusBlockIndex L M x)) Γ where
  ne_nil M q _ := by
    simp only [ne_eq, List.map_eq_nil_iff, Finset.toList_eq_nil]
    exact (hF q).1.ne_empty
  map_base M _ q hq z hz S hS V := by
    obtain ⟨Γ, hΓ, rfl⟩ := List.mem_map.1 hS
    obtain rfl : q = 0 := by
      by_contra h0
      exact torusBlockCenter_add_ne_self z hq h0 hz
    obtain ⟨o, -, -, rfl⟩ := mem_contourFamily.1 ((hF 0).2 (Finset.mem_toList.1 hΓ))
    simp only [axialWord_zero, pathHolonomy_nil]
  gaugeTransform M _ q hq S hS u V z := by
    obtain ⟨Γ, hΓ, rfl⟩ := List.mem_map.1 hS
    have hc := (hF q).2 (Finset.mem_toList.1 hΓ)
    obtain ⟨hi, -⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z
      (mem_blockOffsets.1 hq)
    simp only [hi, pathHolonomy_gaugeTransform, pathEnd_of_mem_contourFamily hc,
      sum_zsmul_single_one]
  congr M _ q hq S hS V V' z h := by
    obtain ⟨Γ, hΓ, rfl⟩ := List.mem_map.1 hS
    obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 ((hF q).2 (Finset.mem_toList.1 hΓ))
    obtain ⟨hi, -⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z
      (mem_blockOffsets.1 hq)
    simp only [hi]
    exact pathHolonomy_congr fun l hl ↦
      h l (torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hq) hl).1
        (torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hq) hl).2
  pattern M M' _ _ _ _ q hq := by
    simp only [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    intro Γ _ V V' z z' h
    obtain ⟨hi, -⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z
      (mem_blockOffsets.1 hq)
    obtain ⟨hi', -⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M')
      z' (mem_blockOffsets.1 hq)
    rw [hi, hi', pathHolonomy_torusBlockCenter_eq_pullback,
      pathHolonomy_torusBlockCenter_eq_pullback]
    exact congrArg (fun U ↦ pathHolonomy (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) U 0 Γ) (funext h)
  analytic M _ _ q hq S hS := by
    obtain ⟨Γ, -, rfl⟩ := List.mem_map.1 hS
    set p := tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)
    obtain ⟨g, hg0, hga, hg⟩ := NormedSpace.exists_analyticAt_eventually_eq_exp_I_smul
      (P := fun (Z : p) (z : ι → ZMod M) ↦ ((pathHolonomy (Pi.single · 1)
        (expField (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ))
          (torusBlockCenter L M z) Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
      (AnalyticAt.pi fun z ↦ (analyticAt_pathHolonomy_expField (Pi.single · 1)
        (torusBlockCenter L M z) Γ 0).comp_of_eq (p.subtypeL.analyticAt 0) rfl)
      (funext fun z ↦ by simp)
    refine ⟨g, hg0, hga, ?_⟩
    filter_upwards [hg] with Z hZg hZ z
    obtain ⟨hi, -⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z
      (mem_blockOffsets.1 hq)
    simp only [hi, coe_pathHolonomy_specialUnitaryField]
    exact hZg z

/-- The words of the contour family of CMP 109 (0.4) are a block transport. -/
theorem isBlockTransport_contourFamily [NeZero L] (M₀ : ℕ) :
    IsBlockTransport (n := n) L M₀ fun M q ↦ (contourFamily q).toList.map fun Γ
      (W : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
      (x : ι → ZMod (L * M)) ↦
        pathHolonomy (Pi.single · 1) W (torusBlockCenter L M (torusBlockIndex L M x)) Γ :=
  isBlockTransport_pathHolonomy isContourChoice_contourFamily M₀

/-- One axial word, the contours `Γ_{y,x}` of CMP 98 (52) from the block centre, is a block
transport. -/
theorem isBlockTransport_axialWord [NeZero L] {o : List ι} (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (M₀ : ℕ) :
    IsBlockTransport (n := n) L M₀ fun M q ↦
      [fun (W : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        (x : ι → ZMod (L * M)) ↦ pathHolonomy (Pi.single · 1) W
          (torusBlockCenter L M (torusBlockIndex L M x)) (axialWord o q)] := by
  simpa only [Finset.toList_singleton, List.map_cons, List.map_nil] using
    isBlockTransport_pathHolonomy (n := n) (L := L) (isContourChoice_axialWord ho ho') M₀

end Words

/-! ### The averaged contour variable (0.11) is a block transport -/

section Mean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n] {L : ℕ}

/-- The averaged contour variable depends only on the transports from its base point, on tori of
any sides. -/
theorem specialUnitaryContourLieMean_eq_of_pathHolonomy_eq {M M' : ℕ}
    {U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ}
    {U' : LatticeLink (ι → ZMod (L * M')) ι → Matrix.specialUnitaryGroup n ℂ}
    {y : ι → ZMod (L * M)} {y' : ι → ZMod (L * M')} (q : ι → ℤ)
    (h : ∀ w, pathHolonomy (Pi.single · 1) U y w = pathHolonomy (Pi.single · 1) U' y' w) :
    specialUnitaryContourLieMean U y q = specialUnitaryContourLieMean U' y' q := by
  have hfam : (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ)) =
      fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U') y' Γ :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) :=
    funext fun Γ ↦ by rw [pathHolonomy_toUnitaryField, pathHolonomy_toUnitaryField, h]
  by_cases hD : (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1) (toUnitaryField U) y Γ :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ)) ∈
        NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule
  · have hD' := hD
    rw [hfam] at hD'
    refine Subtype.ext ?_
    rw [coe_specialUnitaryContourLieMean_of_mem hD, coe_specialUnitaryContourLieMean_of_mem hD']
    unfold contourLieMean
    exact congrArg _ hfam
  · have hD' := hD
    rw [hfam] at hD'
    rw [specialUnitaryContourLieMean_of_not_mem hD, specialUnitaryContourLieMean_of_not_mem hD', h]

/-- Near the flat field, for every small radius `r`, the averaged contour variable of the special
unitary field `exp (i Z)` is the contour barycentre `contourBarycenterC r Z y q`. -/
theorem eventually_coe_specialUnitaryContourLieMean_specialUnitaryField {N : ℕ} [NeZero L]
    [NeZero N] (q : ι → ℤ) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ y : ι → ZMod (L * N),
      ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ),
        ∀ (hZ : fieldStar Z = Z)
          (htr : Z ∈ tracelessFields n (LatticeLink (ι → ZMod (L * N)) ι)),
          (specialUnitaryContourLieMean (specialUnitaryField Z hZ htr) y q : Matrix n n ℂ) =
            contourBarycenterC (Pi.single · 1) r Z y q := by
  have : Nonempty (contourFamily q) := ⟨⟨_, axialWord_mem_contourFamily q⟩⟩
  filter_upwards [eventually_lieExpMean_sl_pathHolonomy_expField_eq (n := n)
    (X := ι → ZMod (L * N)) (Pi.single · 1) q] with r hr y
  have hH : Tendsto (fun Z : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ ↦
      fun Γ : contourFamily q ↦
        ((pathHolonomy (Pi.single · 1) (expField Z) y Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
      (𝓝 0) (𝓝 fun _ ↦ ((1 : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) := by
    have h := (AnalyticAt.pi fun Γ : contourFamily q ↦ analyticAt_pathHolonomy_expField
      (Pi.single · 1) y (Γ : List (ι × Bool))
        (0 : LatticeLink (ι → ZMod (L * N)) ι → Matrix n n ℂ)).continuousAt.tendsto
    simpa using h
  filter_upwards [hr y, hH.eventually (Matrix.eventually_mem_lieExpMeanDomain_sl
    (1 : (Matrix n n ℂ)ˣ))] with Z h₁ h₂ hZ htr
  have hfam : (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1)
      (toUnitaryField (specialUnitaryField Z hZ htr)) y Γ : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ)) = fun Γ : contourFamily q ↦
      ((pathHolonomy (Pi.single · 1) (expField Z) y Γ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) :=
    funext fun Γ ↦ by rw [toUnitaryField_specialUnitaryField, coe_pathHolonomy_unitaryField]
  have hD : (fun Γ : contourFamily q ↦ ((pathHolonomy (Pi.single · 1)
      (toUnitaryField (specialUnitaryField Z hZ htr)) y Γ : unitary (Matrix n n ℂ)) :
        Matrix n n ℂ)) ∈
        NormedSpace.lieExpMeanDomain (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule := by
    rw [hfam]
    exact h₂ fun Γ ↦ det_pathHolonomy_expField (Pi.single · 1) htr y Γ
  rw [coe_specialUnitaryContourLieMean_of_mem hD]
  unfold contourLieMean
  exact (congrArg (lieExpMean (LieAlgebra.SpecialLinear.sl n ℂ).toSubmodule) hfam).trans
    (h₁ htr)

/-- **The averaged contour variable of CMP 109 (0.11) on the mean (0.10) is a block transport** at
the block centres, for every `M₀` (the transport (B) of
`specialUnitaryContourLieMean_torusBlockCenter_tower`, one per offset). -/
theorem isBlockTransport_specialUnitaryContourLieMean [NeZero L] (M₀ : ℕ) :
    IsBlockTransport (n := n) L M₀ fun M _ ↦
      [fun (U : LatticeLink (ι → ZMod (L * M)) ι → Matrix.specialUnitaryGroup n ℂ)
        (x : ι → ZMod (L * M)) ↦ specialUnitaryContourLieMean U
          (torusBlockCenter L M (torusBlockIndex L M x)) (torusBlockOffset L M x)] where
  ne_nil _ _ _ := List.cons_ne_nil _ _
  map_base M _ _ _ z _ S hS V := by
    rw [List.mem_singleton] at hS
    subst hS
    exact specialUnitaryContourLieMean_torusBlockCenter V z
  gaugeTransform M _ q hq S hS u V z := by
    rw [List.mem_singleton] at hS
    subst hS
    obtain ⟨hi, -⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z
      (mem_blockOffsets.1 hq)
    simp only [specialUnitaryContourLieMean_torusBlockOffset_gaugeTransform]
    rw [hi]
  congr M _ q hq S hS V V' z h := by
    rw [List.mem_singleton] at hS
    subst hS
    obtain ⟨hi, ho⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z
      (mem_blockOffsets.1 hq)
    simp only [hi, ho]
    refine LargeField.specialUnitaryContourLieMean_congr fun Γ hΓ l hl ↦ ?_
    obtain ⟨o, hon, -, rfl⟩ := mem_contourFamily.1 hΓ
    exact h l (torusBlockIndex_of_mem_pathLinks_axialWord hon z (mem_blockOffsets.1 hq) hl).1
      (torusBlockIndex_of_mem_pathLinks_axialWord hon z (mem_blockOffsets.1 hq) hl).2
  pattern M M' _ _ _ _ q hq := by
    refine List.Forall₂.cons (fun V V' z z' h ↦ ?_) List.Forall₂.nil
    obtain ⟨hi, ho⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z
      (mem_blockOffsets.1 hq)
    obtain ⟨hi', ho'⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L)
      (N := M') z' (mem_blockOffsets.1 hq)
    simp only [hi, ho, hi', ho']
    exact specialUnitaryContourLieMean_eq_of_pathHolonomy_eq q fun w ↦ by
      rw [pathHolonomy_torusBlockCenter_eq_pullback, pathHolonomy_torusBlockCenter_eq_pullback]
      exact congrArg (fun U ↦ pathHolonomy (fun μ ↦ (Pi.single μ 1 : ι → ℤ)) U 0 w) (funext h)
  analytic M _ _ q hq S hS := by
    rw [List.mem_singleton] at hS
    subst hS
    obtain ⟨r, h₁, h₂⟩ := ((eventually_coe_specialUnitaryContourLieMean_specialUnitaryField
      (n := n) (L := L) (N := M) q).and (eventually_contourBarycenterC (A := Matrix n n ℂ)
        (X := ι → ZMod (L * M)) (Pi.single · 1) q)).exists
    set p := tracelessFields n (LatticeLink (ι → ZMod (L * M)) ι)
    have hT : Tendsto (fun Z : p ↦ (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ))
        (𝓝 0) (𝓝 0) := p.subtypeL.continuous.tendsto' 0 0 rfl
    obtain ⟨g, hg0, hga, hg⟩ := NormedSpace.exists_analyticAt_eventually_eq_exp_I_smul
      (P := fun (Z : p) (z : ι → ZMod M) ↦ contourBarycenterC (Pi.single · 1) r
        (Z : LatticeLink (ι → ZMod (L * M)) ι → Matrix n n ℂ) (torusBlockCenter L M z) q)
      (AnalyticAt.pi fun z ↦ (h₂ (torusBlockCenter L M z)).2.1.comp_of_eq
        (p.subtypeL.analyticAt 0) rfl)
      (funext fun z ↦ (h₂ (torusBlockCenter L M z)).1)
    refine ⟨g, hg0, hga, ?_⟩
    filter_upwards [hg, hT.eventually (Filter.eventually_all.2 fun z ↦
      h₁ (torusBlockCenter L M z))] with Z hZg hZm hZ z
    obtain ⟨hi, ho⟩ := torusBlockIndex_torusBlockOffset_torusBlockCenter_add (L := L) (N := M) z
      (mem_blockOffsets.1 hq)
    simp only [hi, ho]
    rw [hZm z hZ Z.2]
    exact hZg z

end Mean

/-! ### Witnesses -/

section Witness

/-- `-1` is an element of `SU(2)` other than `1`. -/
theorem exists_specialUnitaryGroup_fin_two_ne_one :
    ∃ g : Matrix.specialUnitaryGroup (Fin 2) ℂ, g ≠ 1 := by
  refine ⟨⟨-1, Matrix.mem_specialUnitaryGroup_iff.2 ⟨?_, ?_⟩⟩, fun h ↦ ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff]
    simp
  · simp [Matrix.det_neg]
  · have h1 : (-1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := congrArg Subtype.val h
    have h2 := congrFun (congrFun h1 0) 0
    norm_num at h2

/-- **Witness**: (0.11) on `SU(2)`, `d = 4`, `L = 2` is a member that is not the constant `1`.
Exercises: (iii) non-degeneracy, the nonzero conjunct (a value `≠ 1` at a pure-gauge field, which is
flat: no curvature is exercised). -/
example : let 𝒯 := fun (M : ℕ) (_ : Fin 4 → ℤ) ↦
      [fun (U : LatticeLink (Fin 4 → ZMod (2 * M)) (Fin 4) → Matrix.specialUnitaryGroup (Fin 2) ℂ)
        (x : Fin 4 → ZMod (2 * M)) ↦ specialUnitaryContourLieMean U
          (torusBlockCenter 2 M (torusBlockIndex 2 M x)) (torusBlockOffset 2 M x)]
    IsBlockTransport 2 1 𝒯 ∧ ∃ q ∈ blockOffsets (ι := Fin 4) 2, ∃ S ∈ 𝒯 1 q,
      ∃ (V : LatticeLink (Fin 4 → ZMod (2 * 1)) (Fin 4) → Matrix.specialUnitaryGroup (Fin 2) ℂ)
        (z : Fin 4 → ZMod 1), S V (torusBlockCenter 2 1 z + fun ν ↦ (q ν : ZMod (2 * 1))) ≠ 1 := by
  intro 𝒯
  have h : IsBlockTransport 2 1 𝒯 := isBlockTransport_specialUnitaryContourLieMean 1
  obtain ⟨g, hg⟩ := exists_specialUnitaryGroup_fin_two_ne_one
  exact ⟨h, h.exists_apply_ne_one le_rfl (M := 1) le_rfl 0 hg⟩

/-- **Witness**: the contour-family words on `SU(2)`, `d = 4`, `L = 2`, as above. Exercises: (iii)
non-degeneracy, the nonzero conjunct (flat field). -/
example : let 𝒯 := fun (M : ℕ) (q : Fin 4 → ℤ) ↦ (contourFamily q).toList.map fun Γ
      (W : LatticeLink (Fin 4 → ZMod (2 * M)) (Fin 4) → Matrix.specialUnitaryGroup (Fin 2) ℂ)
      (x : Fin 4 → ZMod (2 * M)) ↦
        pathHolonomy (Pi.single · 1) W (torusBlockCenter 2 M (torusBlockIndex 2 M x)) Γ
    IsBlockTransport 2 1 𝒯 ∧ ∃ q ∈ blockOffsets (ι := Fin 4) 2, ∃ S ∈ 𝒯 1 q,
      ∃ (V : LatticeLink (Fin 4 → ZMod (2 * 1)) (Fin 4) → Matrix.specialUnitaryGroup (Fin 2) ℂ)
        (z : Fin 4 → ZMod 1), S V (torusBlockCenter 2 1 z + fun ν ↦ (q ν : ZMod (2 * 1))) ≠ 1 := by
  intro 𝒯
  have h : IsBlockTransport 2 1 𝒯 := isBlockTransport_contourFamily 1
  obtain ⟨g, hg⟩ := exists_specialUnitaryGroup_fin_two_ne_one
  exact ⟨h, h.exists_apply_ne_one le_rfl (M := 1) le_rfl 0 hg⟩

end Witness

end LatticeGauge
