/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryStrip
public import GibbsMeasure.Model.LatticeGauge.LargeField.AnalyticCore

/-!
# The plain triples of a label and the restrictions of the stored coordinates

`YM3/YM3_main.tex` (upstream `5d883a6`): the plain triple `𝐏_X^{(j)}(𝖴)` (II-90-40, L51160–51165),
the label's bond set `Bd_𝒮` (II-86-10, L51424–51428), the regular current and the plain triple on a
label `𝐏^{(j)}_{Y|𝒮}(𝖴)` (II-86-39, L51539–51556), and the restrictions `𝔮|_X`, `|^{<j}`, `|^{(l)}`
of the stored coordinates (L54499–54501, L54522–54524; II-181-22, L48524–48526).

* `levelCurrent D N K j U`: `J^{(j)}(U)`, the current (I-2-7) at the level-`j` spacing
  `η_j = L^{-j}` of the bare field `U`: the current of the carrier's `realPair` at the traceless
  projection `π`, `𝔤^c`-valued.
* `labelBoundary h k Ξ`: `Bd_𝒮(Y) = Bd(Y) ∩ Bd°(Ω_0^◇)` (II-86-10), `Ω_0^◇ = collaredDomains h k 0`.
* `HasFullStar h k l`: "the full star of `b` is in `Bd°(Ω_0^◇)`" (II-86-39): every plaquette
  through `b` has its corners in `Ω_0^◇`; `labelCurrent h k j U`: the regular current `𝐉`,
  `J^{(j)}(𝖴)(b)` at full stars and `0` otherwise ("`𝐉(b) = 0` at incomplete stars along the
  collar", L51550).
* `plainTriple D N K j Ξ U`: `𝐏_X^{(j)}(𝖴) = (U|_{Bd(X)}, 0, J^{(j)}(U)|_{Bd(X)})` (II-90-40) on the
  bare-site region `Ξ` of `X` (`Bd(X)` the links meeting `Ξ`, the convention of `restrictTriple`);
  `labelTriple h k j Ξ U`: `𝐏^{(j)}_{Y|𝒮}(𝖴) = (𝖴|_{Bd(Y)}, 0, 𝐉)` (II-86-39).
* `labelTriple_eq_plainTriple`: the label triple is the plain triple (II-90-40) when every bond of
  `Bd(X)` has its full star in `Bd°(Ω_0^◇)` — the exact condition of II-86-39 (the hypothesis
  `Bd_𝒮(X) = Bd(X)` alone does not give it: a bond inner to `Ω_0^◇` may have an incomplete star).
* `restrictTriple_labelTriple`: `ρ_{X′}^{j→i} 𝐏^{(j)}_{Y|𝒮}(𝖴) = 𝐏^{(i)}_{X′|𝒮}(𝖴)` for `X′ ⊂ Y`,
  `i ≤ j` (L51551–51556: "Restriction preserves completeness of each tested star, and the
  current scales by `L^{-3(j-i)}`"; `levelCurrent_eq_smul`), and `restrictTriple_plainTriple`,
  (II-90-49, L51176–51180).
* `StoredField D N K`: the stored fields `𝔮 = (𝔮_l)_l`; `storedField h k U`: the stored
  coordinates `(𝔮_l)_{l<k}` of a history of depth `k` on `𝔛_l^{E+}` (II-58-20, L44085–44087),
  zero elsewhere; `storedRestrict Ξ 𝔮`: `𝔮|_X`, the stored coordinates at the level-`l` bonds with
  both endpoints in `X`; `storedBelow j 𝔮`, `storedAt l 𝔮`: `𝔮|^{<j}`, `𝔮|^{(l)}`, the levels `< j`,
  resp. `= l` (L54499–54501: "together with its stored coordinates of levels `< j`, respectively
  level `l`"; L54522–54524: `𝔮_X = (𝔮|_X)|^{<j}` or `(𝔮|_X)|^{(l)}`).
* `storedRestrict_storedRestrict` (II-181-22, L48524–48526): `(𝔮|_{X_1})|_X = 𝔮|_X` for `X ⊂ X_1`;
  `storedRestrict_univ`, `storedBelow_storedRestrict`, `storedAt_storedRestrict`.

* `coe_levelCurrent_fin_two`, `levelCurrent_eq_realPair_snd`: at two colours the level current IS
  the no-projection current of `realPair` (the carrier's `finiteTotal`, L37305–37307): the staple
  holonomies of an `SU(2)` field have real trace (`trace_im_eq_zero_fin_two`), so their imaginary
  parts are traceless and `π` acts as the identity (`trace_unitsImPart_pathHolonomy_fin_two`). The
  two objects differ only in their type (`𝔰𝔩(n, ℂ)`-valued through `π` for every `n`, resp.
  matrix-valued); they are one object at the source's `SU(2)`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (x : ℕ → ℝ) (N K : ℕ)

/-! ### The level current and the plain triples -/

/-- **The level-`j` current** `J^{(j)}(U)` (YM3_main.tex (I-2-7), L37305–37307, II-90-40): the
current of the carrier's real pair `(U, J_j(U))` (`realPair`, CMP 109 (1.8)–(1.9)) at the spacing
`η_j = L^{-j}` and the traceless projection `π`, read in `𝔤^c = 𝔰𝔩(n, ℂ)` (its values are
traceless). One object with `realPair`: at two colours `π` acts as the identity
(`levelCurrent_eq_realPair_snd`). -/
noncomputable def levelCurrent (j : ℕ) (U : LevelField ι n D.L N K) :
    Form ι n (BareSite ι D.L N K) :=
  fun l ↦ ⟨(realPair (towerSize D.L N K) D.L (Matrix.tracelessPartCLM n) j
      (toUnitaryLevelField U)).2 l, by
    rw [tracelessSubmodule, LinearMap.mem_ker, Matrix.traceLinearMap_apply]
    simp [realPair, current, Matrix.trace_sum, Matrix.trace_tracelessPartCLM]⟩

/-- **The current scales by `L^{-3(j-i)}` between the levels** (YM3_main.tex L51363:
`J^{(i)} = L^{-3(j-i)} J^{(j)}`; L51555–51556): `J^{(i)}(U) = λ³ J^{(j)}(U)`, `λ = L^{-(j-i)}`,
`i ≤ j`, `L > 0`. -/
theorem levelCurrent_eq_smul (hL : 0 < D.L) {i j : ℕ} (h : i ≤ j) (U : LevelField ι n D.L N K)
    (l : LatticeLink (BareSite ι D.L N K) ι) :
    D.levelCurrent N K i U l =
      ((levelSpacing D.L (j - i) ^ 3 : ℝ) : ℂ) • D.levelCurrent N K j U l := by
  have hη : levelSpacing D.L j = levelSpacing D.L i * levelSpacing D.L (j - i) :=
    (levelSpacing_mul_levelSpacing_sub D.L h).symm
  have hlam : levelSpacing D.L (j - i) ≠ 0 := (levelSpacing_pos hL _).ne'
  apply Subtype.ext
  simp only [levelCurrent, realPair, Submodule.coe_smul, current, Complex.coe_smul, smul_smul]
  congr 1
  rw [hη, mul_pow, mul_inv, ← mul_assoc, mul_comm (levelSpacing D.L (j - i) ^ 3),
    mul_assoc, mul_inv_cancel₀ (pow_ne_zero 3 hlam), mul_one]

open Classical in
/-- **The plain triple** `𝐏_X^{(j)}(𝖴) = (U|_{Bd(X)}, 0, J^{(j)}(U)|_{Bd(X)})` (YM3_main.tex
(II-90-40), L51160–51165) on the bare-site region `Ξ` of `X`: the configuration and the level-`j`
current on the links meeting `Ξ`, the identity and zero elsewhere (the convention of
`restrictTriple`), the complex perturbation `0`. -/
noncomputable def plainTriple (j : ℕ) (Ξ : Set (BareSite ι D.L N K)) (U : LevelField ι n D.L N K) :
    Triple ι n (BareSite ι D.L N K) :=
  (fun l ↦ if l.Meets (Pi.single · 1) Ξ then U l else 1, 0,
    fun l ↦ if l.Meets (Pi.single · 1) Ξ then D.levelCurrent N K j U l else 0)

/-- **(II-90-49)** (YM3_main.tex L51176–51180): `ρ_{X′}^{j→i} 𝐏_X^{(j)}(𝖴) = 𝐏_{X′}^{(i)}(𝖴)` for
`X′ ⊂ X`, `i ≤ j`, `L > 0`. -/
theorem restrictTriple_plainTriple (hL : 0 < D.L) {i j : ℕ} (h : i ≤ j)
    {Ξ Ξ' : Set (BareSite ι D.L N K)} (hΞ : Ξ' ⊆ Ξ) (U : LevelField ι n D.L N K) :
    restrictTriple D N K j i Ξ' (D.plainTriple N K j Ξ U) = D.plainTriple N K i Ξ' U := by
  classical
  refine Prod.ext (funext fun l ↦ ?_) (Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_))
  · simp only [restrictTriple, plainTriple]
    split_ifs with h1 h2
    · rfl
    · exact absurd (h1.mono hΞ) h2
    · rfl
  · simp [restrictTriple, plainTriple]
  · simp only [restrictTriple, plainTriple]
    split_ifs with h1 h2
    · exact (D.levelCurrent_eq_smul N K hL h U l).symm
    · exact absurd (h1.mono hΞ) h2
    · rfl

/-! ### The stored fields and their restrictions -/

/-- **The stored fields** `𝔮 = (𝔮_l)_l`: a Lie-algebra field on the level-`l` bonds at every level
(YM3_main.tex II-58-20, L44085–44087: `𝔮_l ∈ 𝔤^{𝔛_l^{E+}}`). -/
abbrev StoredField : Type _ :=
  (l : ℕ) → D.HistoryBond N K l → selfAdjoint (Matrix n n ℂ)

open Classical in
/-- **The restriction of stored coordinates to a region** `𝔮|_X` (YM3_main.tex L48524–48526,
L54522–54524, L62152): the stored coordinates at the level-`l` bonds both of whose endpoints lie
in `X` (`B_l(X)`), zero at the other bonds. -/
noncomputable def storedRestrict (Ξ : Set (BareSite ι D.L N K)) (q : D.StoredField N K) :
    D.StoredField N K :=
  fun l b ↦ if ∀ y ∈ linkEnds b, levelEmbedN D.L N K (K - l) y ∈ Ξ then q l b else 0

open Classical in
/-- **The stored coordinates of the levels below `j`** `𝔮|^{<j}` (YM3_main.tex L54499–54501,
L54523). -/
def storedBelow (j : ℕ) (q : D.StoredField N K) : D.StoredField N K :=
  fun l b ↦ if l < j then q l b else 0

open Classical in
/-- **The stored coordinates of the level `l`** `𝔮|^{(l)}` (YM3_main.tex L54500–54501, L54524). -/
def storedAt (l₀ : ℕ) (q : D.StoredField N K) : D.StoredField N K :=
  fun l b ↦ if l = l₀ then q l b else 0

omit [Fintype n] [DecidableEq n] in
/-- **(II-181-22)** (YM3_main.tex L48524–48526): `(𝔮|_{X_1})|_X = 𝔮|_X` for `X ⊂ X_1`. -/
theorem storedRestrict_storedRestrict {Ξ Ξ₁ : Set (BareSite ι D.L N K)} (hΞ : Ξ ⊆ Ξ₁)
    (q : D.StoredField N K) :
    D.storedRestrict N K Ξ (D.storedRestrict N K Ξ₁ q) = D.storedRestrict N K Ξ q := by
  classical
  funext l b
  simp only [storedRestrict]
  split_ifs with h1 h2
  · rfl
  · exact absurd (fun y hy ↦ hΞ (h1 y hy)) h2
  · rfl

omit [Fintype n] [DecidableEq n] in
/-- **Witness**: the restriction to the whole torus is the identity. -/
theorem storedRestrict_univ (q : D.StoredField N K) :
    D.storedRestrict N K Set.univ q = q := by
  classical
  funext l b
  simp [storedRestrict]

omit [Fintype n] [DecidableEq n] in
/-- The level and region restrictions commute: `(𝔮|_X)|^{<j} = (𝔮|^{<j})|_X`. -/
theorem storedBelow_storedRestrict (j : ℕ) (Ξ : Set (BareSite ι D.L N K)) (q : D.StoredField N K) :
    D.storedBelow N K j (D.storedRestrict N K Ξ q) =
      D.storedRestrict N K Ξ (D.storedBelow N K j q) := by
  classical
  funext l b
  simp only [storedBelow, storedRestrict]
  split_ifs <;> rfl

omit [Fintype n] [DecidableEq n] in
/-- The level and region restrictions commute: `(𝔮|_X)|^{(l)} = (𝔮|^{(l)})|_X`. -/
theorem storedAt_storedRestrict (l₀ : ℕ) (Ξ : Set (BareSite ι D.L N K))
    (q : D.StoredField N K) :
    D.storedAt N K l₀ (D.storedRestrict N K Ξ q) =
      D.storedRestrict N K Ξ (D.storedAt N K l₀ q) := by
  classical
  funext l b
  simp only [storedAt, storedRestrict]
  split_ifs <;> rfl

variable [NeZero D.L] [NeZero N]

/-! ### The label's bonds, the regular current and the label triple -/

/-- **The label's bond set** `Bd_𝒮(Y) = Bd(Y) ∩ Bd°(Ω_0^◇)` (YM3_main.tex (II-86-10),
L51424–51428) at the label of step `k + 1`: the links meeting `Ξ` which are inner to
`Ω_0^◇ = collaredDomains h k 0` ("Outside this bond set the domain imposes no local curvature or
potential bound"). -/
def labelBoundary (h : D.HistoryRecord x N K) (k : ℕ) (Ξ : Set (BareSite ι D.L N K)) :
    Set (LatticeLink (BareSite ι D.L N K) ι) :=
  {l | l.Meets (Pi.single · 1) Ξ ∧
    IsInnerLink (Pi.single · 1) (↑(D.collaredDomains x N K h k 0) : Set _) l}

/-- **A bond with its full star in `Bd°(Ω_0^◇)`** (YM3_main.tex (II-86-39), L51545–51547): every
plaquette through the bond has all its corners in `Ω_0^◇`. -/
def HasFullStar (h : D.HistoryRecord x N K) (k : ℕ) (l : LatticeLink (BareSite ι D.L N K) ι) :
    Prop :=
  ∀ p : LatticePlaquette (BareSite ι D.L N K) ι, l ∈ p.links (Pi.single · 1) →
    p.corners (Pi.single · 1) ⊆ ↑(D.collaredDomains x N K h k 0)

open Classical in
/-- **The regular current of the label** `𝐉` (YM3_main.tex (II-86-39), L51543–51549):
`J^{(j)}(𝖴)(b)` where the full star of `b` is in `Bd°(Ω_0^◇)`, `0` otherwise. -/
noncomputable def labelCurrent (h : D.HistoryRecord x N K) (k j : ℕ)
    (U : LevelField ι n D.L N K) : Form ι n (BareSite ι D.L N K) :=
  fun l ↦ if D.HasFullStar x N K h k l then D.levelCurrent N K j U l else 0

open Classical in
/-- **The plain triple on a label** `𝐏^{(j)}_{Y|𝒮}(𝖴) = (𝖴|_{Bd(Y)}, 0, 𝐉)` (YM3_main.tex
(II-86-39), L51539–51549), the regular current `𝐉` on the links meeting `Ξ`. -/
noncomputable def labelTriple (h : D.HistoryRecord x N K) (k j : ℕ) (Ξ : Set (BareSite ι D.L N K))
    (U : LevelField ι n D.L N K) : Triple ι n (BareSite ι D.L N K) :=
  (fun l ↦ if l.Meets (Pi.single · 1) Ξ then U l else 1, 0,
    fun l ↦ if l.Meets (Pi.single · 1) Ξ then D.labelCurrent x N K h k j U l else 0)

/-- **The label triple is the plain triple (II-90-40) at complete stars**: when every bond of
`Bd(X)` has its full star in `Bd°(Ω_0^◇)`, `𝐏^{(j)}_{X|𝒮}(𝖴) = 𝐏_X^{(j)}(𝖴)` (YM3_main.tex
II-86-39 with II-90-40; the regular current is `J^{(j)}` on such bonds). -/
theorem labelTriple_eq_plainTriple {h : D.HistoryRecord x N K} {k j : ℕ}
    {Ξ : Set (BareSite ι D.L N K)} (hstar : ∀ l : LatticeLink (BareSite ι D.L N K) ι,
      l.Meets (Pi.single · 1) Ξ → D.HasFullStar x N K h k l) (U : LevelField ι n D.L N K) :
    D.labelTriple x N K h k j Ξ U = D.plainTriple N K j Ξ U := by
  classical
  refine Prod.ext rfl (Prod.ext rfl (funext fun l ↦ ?_))
  simp only [labelTriple, plainTriple, labelCurrent]
  split_ifs with h1 h2
  · rfl
  · exact absurd (hstar l h1) h2
  · rfl

/-- **Restriction of the label triples** (YM3_main.tex L51551–51556): for `X′ ⊂ Y`, `i ≤ j`,
`ρ_{X′}^{j→i} 𝐏^{(j)}_{Y|𝒮}(𝖴) = 𝐏^{(i)}_{X′|𝒮}(𝖴)` — "Restriction preserves completeness of each
tested star, and the current scales by `L^{-3(j-i)}`" (`L > 0`). -/
theorem restrictTriple_labelTriple (hL : 0 < D.L) {h : D.HistoryRecord x N K} {k i j : ℕ}
    (hij : i ≤ j) {Ξ Ξ' : Set (BareSite ι D.L N K)} (hΞ : Ξ' ⊆ Ξ) (U : LevelField ι n D.L N K) :
    restrictTriple D N K j i Ξ' (D.labelTriple x N K h k j Ξ U) =
      D.labelTriple x N K h k i Ξ' U := by
  classical
  refine Prod.ext (funext fun l ↦ ?_) (Prod.ext (funext fun l ↦ ?_) (funext fun l ↦ ?_))
  · simp only [restrictTriple, labelTriple]
    split_ifs with h1 h2
    · rfl
    · exact absurd (h1.mono hΞ) h2
    · rfl
  · simp [restrictTriple, labelTriple]
  · simp only [restrictTriple, labelTriple, labelCurrent]
    split_ifs with h1 h2 h3
    · exact (D.levelCurrent_eq_smul N K hL hij U l).symm
    · simp
    · exact absurd (h1.mono hΞ) h2
    · simp
    · rfl

/-! ### The stored coordinates of a history -/

open Classical in
/-- **The stored coordinates of a history of depth `k`** `𝔮 = (𝔮_l)_{l<k}` (YM3_main.tex II-58-20,
L44085–44087; `𝔮_l = 𝖺′_l`, `storedCoordinate`) on the external bonds `𝔛_l^{E+}`, zero at the other
levels and bonds. -/
noncomputable def storedField (h : D.HistoryRecord x N K) (k : ℕ) (U : LevelField ι n D.L N K) :
    D.StoredField N K :=
  fun l b ↦ if l < k ∧ b ∈ D.externalBonds x N K h l then D.storedCoordinate x N K h l U b else 0

end ConstructionData

/-! ### The level current at two colours -/

section FinTwo

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L N m : ℕ}

omit [Fintype ι] in
/-- **The imaginary part of a staple holonomy of an `SU(2)` field is traceless**: the holonomy
lies in `SU(2)` (`map_pathHolonomy`), whose elements have real trace
(`trace_im_eq_zero_fin_two`), and `ℑ W = (W - W⋆)/2i`. -/
theorem trace_unitsImPart_pathHolonomy_fin_two (U : LevelField ι (Fin 2) L N m)
    (x : ι → ZMod (towerSize L N m)) (w : List (ι × Bool)) :
    Matrix.trace (unitsImPart (pathHolonomy (Pi.single · 1) (toUnitaryLevelField U) x w) :
      Matrix (Fin 2) (Fin 2) ℂ) = 0 := by
  have hmem : pathHolonomy (Pi.single · 1) (toUnitaryLevelField U) x w =
      Matrix.specialUnitaryGroup.toUnitary (pathHolonomy (Pi.single · 1) U x w) :=
    (map_pathHolonomy U Matrix.specialUnitaryGroup.toUnitary x w).symm
  have htr : (star ((pathHolonomy (Pi.single · 1) U x w : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
      Matrix (Fin 2) (Fin 2) ℂ)).trace =
      ((pathHolonomy (Pi.single · 1) U x w : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
        Matrix (Fin 2) (Fin 2) ℂ).trace := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]
    exact Complex.conj_eq_iff_im.2 (trace_im_eq_zero_fin_two _)
  rw [hmem, unitsImPart_unitary, imaginaryPart_apply_coe,
    Matrix.specialUnitaryGroup.coe_toUnitary, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_sub, htr, sub_self, smul_zero, smul_zero]

end FinTwo

namespace ConstructionData

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (D : ConstructionData ι (Fin 2)) (N K : ℕ)

/-- **At two colours the level current is the no-projection current** (YM3_main.tex (I-2-7),
L37305–37307; the carrier's `realPair` with `proj = id`, `finiteTotal`): the traceless projection
`π` is the identity on the imaginary parts of the staple holonomies of an `SU(2)` field
(`trace_unitsImPart_pathHolonomy_fin_two`, `Matrix.tracelessPartCLM_of_trace_eq_zero`). -/
theorem coe_levelCurrent_fin_two (j : ℕ) (U : LevelField ι (Fin 2) D.L N K)
    (l : LatticeLink (BareSite ι D.L N K) ι) :
    (D.levelCurrent N K j U l : Matrix (Fin 2) (Fin 2) ℂ) =
      current (Pi.single · 1) (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ))
        (levelSpacing D.L j) (toUnitaryLevelField U) l := by
  change current (Pi.single · 1) (Matrix.tracelessPartCLM (Fin 2)) (levelSpacing D.L j)
    (toUnitaryLevelField U) l = _
  simp only [current, ContinuousLinearMap.id_apply]
  refine congrArg _ (Finset.sum_congr rfl fun ν _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
  exact Matrix.tracelessPartCLM_of_trace_eq_zero (trace_unitsImPart_pathHolonomy_fin_two U _ _)

/-- **`J^{(j)}(U)` is the current of the real pair** `(U, J_j(U))` of the carrier (`realPair` at
`proj = id`, the pair at which `finiteTotal` evaluates the pointed terms), at two colours. -/
theorem levelCurrent_eq_realPair_snd (j : ℕ) (U : LevelField ι (Fin 2) D.L N K) :
    (fun l ↦ (D.levelCurrent N K j U l : Matrix (Fin 2) (Fin 2) ℂ)) =
      (realPair (towerSize D.L N K) D.L (ContinuousLinearMap.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)) j
        (toUnitaryLevelField U)).2 :=
  funext fun l ↦ D.coe_levelCurrent_fin_two N K j U l

end ConstructionData

end LatticeGauge.LargeField
