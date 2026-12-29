/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.HistoryZones
public import GibbsMeasure.Model.LatticeGauge.LargeField.StripMap

/-!
# The strip coordinate and the stored coordinates of a history step

`YM3/YM3_main.tex` (upstream `5d883a6`), §history-coordinates L44079–44083, §history-strip-
substitution (II-26-83, L44530–44546), II-13-30 (L45147–45150) and the zone reading (II-58-37,
L45384–45411, L46369–46377), at step `t = k + 1` of a history `h` on the level-`k` bonds.

* `stripShift h k U b`: the shift `H_b = (1/i) log[V_k^{bg◇}(b) V_k^{bg,loc◇}(b)⁻¹]` (II-13-30)
  between the collared background (`collaredBackground` at the history's label, as in
  `relativeBond`) and the local strip background (`localStripBackground`).
* `bondCutoff h k b`: the cutoff of a bond (L44533–44535): "the cutoff case at `b ∈ 𝒵_θ`", the
  angle `θ = ϑ_co(|·|/δ_k)` (`stripAngle stripCutoff δ_k`), "the plain case at `b ∈ 𝒵_1`", `θ = 1`
  (also off the zone, where the strip map is not applied).
* `stripCoordinate h k U b`: the strip coordinate `𝒜_k^{′◇}(b)` (L44079–44083): on a zone bond the
  logarithm of the unique `Ψ_{H_b}`-preimage of `V_k(b) V_k^{bg,loc◇}(b)⁻¹` ("the physical value is
  `Ψ_b^◇(e^{i g_k a′(b)}) V_k^{bg,loc}(b)`", L46374–46376), and the fluctuation field `𝒜_k(b)` off
  the zone (II-26-83, second line); `storedCoordinate h k U b`: `𝔮_k = 𝖺′_k = g_k⁻¹ 𝒜_k^{′◇}`
  (L44082–44083), `g_k = x_k^{-1/2}`.
* `stripCoordinateDefined h k U b`: its domain on a zone bond (L44544–44546: "Its real domain
  requires `g_k|𝖺′(b)| < π` on zone bonds and the definedness of the logarithms"): both
  backgrounds defined, `H_b` defined, the preimage unique, its logarithm defined.
* `stripSubstitution h k 𝖺′ 𝔥 b`: `Ψ̌(𝖺′, 𝔥)(b) = g_k⁻¹ f_{H_b}(g_k 𝖺′(b))` on `𝒵`, `𝖺′(b)` off it
  (II-26-83); `stripSubstitution_storedCoordinate` (II-26-83 at the built objects): the
  substitution of the stored coordinate and the shifts is the scaled fluctuation field,
  `Ψ̌(𝔮_k, 𝔥)(b) = g_k⁻¹ 𝒜_k(b)`, on every bond (`_of_notMem`, `_of_mem`).
* `zoneReading h k 𝔮 U b`: the zone reading `V_k[𝐯, 𝔮](b) = e^{i g_k 𝔮_k(b)} V_k^{bg,loc◇}(b)`
  (II-58-37); `stripMap_zoneReading` (the inverse of the substitution on `𝒵`, L45409–45411,
  L46374–46376): `Ψ_{H_b}(e^{i g_k 𝔮_k(b)}) V_k^{bg,loc◇}(b) = V_k(b)` on the zone;
  `zoneReading_eq_blockField_of_mem_plainZone`: on `𝒵_1` the reading is the physical field
  ("These agree on `𝒵_1`", L46377).
* `fluctuationField_eq_stripCoordinate_of_le` (lem II-26-71 at the step): on the cutoff zone,
  below `4δ_k/3` the strip coordinate is the fluctuation field.

The intrinsic logarithm is the principal argument `Unitary.argSelfAdjoint`, defined on
`‖W - 1‖ < 2`, which is `W ≠ -1` in `SU(2)`
(`Matrix.specialUnitaryGroup.norm_sub_one_lt_two_fin_two`).
-/

@[expose] public section

open Finset selfAdjoint Unitary
open scoped Matrix.Norms.L2Operator

namespace LatticeGauge.LargeField

/-- `SU(n) → U(n)` sends `g h⁻¹` to `g (star h)`. -/
theorem toUnitary_mul_inv {n : Type*} [Fintype n] [DecidableEq n]
    (g h : Matrix.specialUnitaryGroup n ℂ) :
    Matrix.specialUnitaryGroup.toUnitary (g * h⁻¹) =
      Matrix.specialUnitaryGroup.toUnitary g * star (Matrix.specialUnitaryGroup.toUnitary h) := by
  rw [map_mul, map_inv, Unitary.star_eq_inv]

namespace ConstructionData

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
  (D : ConstructionData ι n) (x : ℕ → ℝ) (N K : ℕ) [NeZero D.L] [NeZero N]

/-! ### The shift and the cutoff of a bond -/

/-- **The strip shift** `H_b = (1/i) log[V_k^{bg◇}(b) V_k^{bg,loc◇}(b)⁻¹]` (YM3_main.tex
(II-13-30), L45147–45150): the principal argument of the collared background (at the history's
collared label and domain, the actual datum) times the inverse local strip background. -/
noncomputable def stripShift (h : D.HistoryRecord x N K) (k : ℕ) (U : LevelField ι n D.L N K)
    (b : D.HistoryBond N K k) : selfAdjoint (Matrix n n ℂ) :=
  argSelfAdjoint (Matrix.specialUnitaryGroup.toUnitary
      (D.collaredBackground x N K k (D.collaredDomains x N K h k) (D.historyDomain x N K h k)
        (D.actualDatum N K (D.collaredDomains x N K h k) U) b) *
    star (Matrix.specialUnitaryGroup.toUnitary (D.localStripBackground x N K h k U b)))

open Classical in
/-- **The cutoff of a bond** (YM3_main.tex L44533–44535): the cutoff case `θ = ϑ_co(|·|/δ_k)` on
the cutoff zone `𝒵_θ`, the plain case `θ = 1` elsewhere (`δ_k = fluctuationThreshold … g_k`,
`g_k = x_k^{-1/2}`). -/
noncomputable def bondCutoff (h : D.HistoryRecord x N K) (k : ℕ) (b : D.HistoryBond N K k) :
    unitary (Matrix n n ℂ) → ℝ :=
  if b ∈ D.cutoffZone x N K h k then
    stripAngle stripCutoff (fluctuationThreshold D.A₀ D.A₁ D.p₀ (Real.sqrt (x k))⁻¹)
  else fun _ ↦ 1

omit [NeZero D.L] [NeZero N] in
/-- Off the cutoff zone the cutoff is the plain one. -/
theorem bondCutoff_of_notMem {h : D.HistoryRecord x N K} {k : ℕ} {b : D.HistoryBond N K k}
    (hb : b ∉ D.cutoffZone x N K h k) : D.bondCutoff x N K h k b = fun _ ↦ 1 := by
  rw [bondCutoff, ite_eq_right hb]

omit [NeZero D.L] [NeZero N] in
/-- On the cutoff zone the cutoff is the angle of `ϑ_co` at `δ_k`. -/
theorem bondCutoff_of_mem {h : D.HistoryRecord x N K} {k : ℕ} {b : D.HistoryBond N K k}
    (hb : b ∈ D.cutoffZone x N K h k) :
    D.bondCutoff x N K h k b =
      stripAngle stripCutoff (fluctuationThreshold D.A₀ D.A₁ D.p₀ (Real.sqrt (x k))⁻¹) := by
  rw [bondCutoff, ite_eq_left hb]

/-! ### The strip coordinate and the stored coordinate -/

open Classical in
/-- **The strip coordinate** `𝒜_k^{′◇}(b)` (YM3_main.tex L44079–44083, L46374–46376): on a zone
bond, the logarithm of the unique `Ψ_{H_b}`-preimage of `V_k(b) V_k^{bg,loc◇}(b)⁻¹` (so that the
physical field is `Ψ_{H_b}(e^{i 𝒜′(b)}) V_k^{bg,loc◇}(b)`); off the zone, the fluctuation field
`𝒜_k(b)` (II-26-83, second line). -/
noncomputable def stripCoordinate (h : D.HistoryRecord x N K) (k : ℕ)
    (U : LevelField ι n D.L N K) (b : D.HistoryBond N K k) : selfAdjoint (Matrix n n ℂ) :=
  if b ∈ D.stripZone x N K h k then
    argSelfAdjoint (stripMapInv (D.bondCutoff x N K h k b) (D.stripShift x N K h k U b)
      (Matrix.specialUnitaryGroup.toUnitary (D.blockField N K k U b) *
        star (Matrix.specialUnitaryGroup.toUnitary (D.localStripBackground x N K h k U b))))
  else D.fluctuationField x N K h k U b

/-- **Off the zone the strip coordinate is the fluctuation field** (II-26-83, second line). -/
theorem stripCoordinate_of_notMem {h : D.HistoryRecord x N K} {k : ℕ} {U : LevelField ι n D.L N K}
    {b : D.HistoryBond N K k} (hb : b ∉ D.stripZone x N K h k) :
    D.stripCoordinate x N K h k U b = D.fluctuationField x N K h k U b := by
  rw [stripCoordinate, ite_eq_right hb]

/-- **The stored coordinate** `𝔮_k = 𝖺′_k = g_k⁻¹ 𝒜_k^{′◇}` (YM3_main.tex L44082–44083, II-58-20),
`g_k⁻¹ = √x_k`. -/
noncomputable def storedCoordinate (h : D.HistoryRecord x N K) (k : ℕ)
    (U : LevelField ι n D.L N K) (b : D.HistoryBond N K k) : selfAdjoint (Matrix n n ℂ) :=
  Real.sqrt (x k) • D.stripCoordinate x N K h k U b

/-- **The domain of the strip coordinate on a zone bond** (YM3_main.tex L44544–44546): the collared
background is stably defined at the actual datum, the local strip background is defined on the
component of the bond, the shift `H_b` exists (`V_k^{bg◇}(b) V_k^{bg,loc◇}(b)⁻¹` within `2` of `1`,
i.e. `≠ -1` in `SU(2)`), the `Ψ_{H_b}`-preimage of `V_k(b) V_k^{bg,loc◇}(b)⁻¹` is unique and its
logarithm is defined. -/
def stripCoordinateDefined (h : D.HistoryRecord x N K) (k : ℕ) (U : LevelField ι n D.L N K)
    (b : D.HistoryBond N K k) : Prop :=
  IsStablyDefinedAt {V | D.collaredBackgroundDefined x N K k (D.collaredDomains x N K h k)
        (D.historyDomain x N K h k) V}
      (D.collaredBackground x N K k (D.collaredDomains x N K h k) (D.historyDomain x N K h k))
      (D.actualDatum N K (D.collaredDomains x N K h k) U) ∧
    D.localStripBackgroundDefined x N K h k (levelEmbedN D.L N K (K - k) b.site) U ∧
    ‖((Matrix.specialUnitaryGroup.toUnitary
        (D.collaredBackground x N K k (D.collaredDomains x N K h k) (D.historyDomain x N K h k)
          (D.actualDatum N K (D.collaredDomains x N K h k) U) b) *
        star (Matrix.specialUnitaryGroup.toUnitary (D.localStripBackground x N K h k U b)) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 2 ∧
    (∃! W', stripMap (D.bondCutoff x N K h k b) (D.stripShift x N K h k U b) W' =
      Matrix.specialUnitaryGroup.toUnitary (D.blockField N K k U b) *
        star (Matrix.specialUnitaryGroup.toUnitary (D.localStripBackground x N K h k U b))) ∧
    ‖((stripMapInv (D.bondCutoff x N K h k b) (D.stripShift x N K h k U b)
        (Matrix.specialUnitaryGroup.toUnitary (D.blockField N K k U b) *
          star (Matrix.specialUnitaryGroup.toUnitary (D.localStripBackground x N K h k U b))) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ < 2

/-! ### The strip substitution (II-26-83) at the built objects -/

open Classical in
/-- **The strip substitution** `Ψ̌(𝖺′, 𝔥)(b)` (YM3_main.tex (II-26-83), L44538–44543) of a scaled
field `𝖺′` and shifts `𝔥 = (H_b)_b`: `g_k⁻¹ f_{H_b}(g_k 𝖺′(b))` on the zone (the cutoff case on
`𝒵_θ`, the plain case on `𝒵_1`: `bondCutoff`), `𝖺′(b)` off it. -/
noncomputable def stripSubstitution (h : D.HistoryRecord x N K) (k : ℕ)
    (a' H : D.HistoryBond N K k → selfAdjoint (Matrix n n ℂ)) (b : D.HistoryBond N K k) :
    selfAdjoint (Matrix n n ℂ) :=
  if b ∈ D.stripZone x N K h k then
    Real.sqrt (x k) • stripChart (D.bondCutoff x N K h k b) (H b) ((Real.sqrt (x k))⁻¹ • a' b)
  else a' b

/-- **(II-26-83) at the built objects, off the zone**: `Ψ̌(𝔮_k, 𝔥)(b) = 𝖺(b) = g_k⁻¹ 𝒜_k(b)`. -/
theorem stripSubstitution_storedCoordinate_of_notMem {h : D.HistoryRecord x N K} {k : ℕ}
    {U : LevelField ι n D.L N K} {b : D.HistoryBond N K k} (hb : b ∉ D.stripZone x N K h k) :
    D.stripSubstitution x N K h k (D.storedCoordinate x N K h k U) (D.stripShift x N K h k U) b =
      Real.sqrt (x k) • D.fluctuationField x N K h k U b := by
  rw [stripSubstitution, ite_eq_right hb, storedCoordinate, stripCoordinate_of_notMem _ _ _ _ hb]

/-- **(II-26-83) at the built objects, on the zone** (YM3_main.tex L44538–44543 with II-13-30):
on a zone bond in the domain of the strip coordinate, `x_k > 0`, the substitution of the stored
coordinate and the shift is the scaled fluctuation field, `Ψ̌(𝔮_k, 𝔥)(b) = g_k⁻¹ 𝒜_k(b)`:
`f_{H_b}(𝒜_k^{′◇}(b)) = (1/i) log[V_k(b) V_k^{bg◇}(b)⁻¹]`. -/
theorem stripSubstitution_storedCoordinate_of_mem {h : D.HistoryRecord x N K} {k : ℕ}
    {U : LevelField ι n D.L N K} {b : D.HistoryBond N K k} (hx : 0 < x k)
    (hb : b ∈ D.stripZone x N K h k) (hd : D.stripCoordinateDefined x N K h k U b) :
    D.stripSubstitution x N K h k (D.storedCoordinate x N K h k U) (D.stripShift x N K h k U) b =
      Real.sqrt (x k) • D.fluctuationField x N K h k U b := by
  obtain ⟨-, -, hH, hW, h1⟩ := hd
  have hs : Real.sqrt (x k) ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  rw [stripSubstitution, ite_eq_left hb, storedCoordinate, inv_smul_smul₀ hs, stripCoordinate,
    ite_eq_left hb, fluctuationField, relativeBond, toUnitary_mul_inv]
  congr 1
  exact stripChart_argSelfAdjoint_stripMapInv (expUnitary_argSelfAdjoint hH) hW h1

/-! ### The zone reading (II-58-37) -/

/-- **The zone reading** `V_k[𝐯, 𝔮](b) = e^{i g_k 𝔮_k(b)} V_k^{bg,loc◇}(b)` (YM3_main.tex
(II-58-37), L45388–45391) of stored coordinates `𝔮`, the local background read at the field `U`
(its determining free coordinates in the component of `b`). -/
noncomputable def zoneReading (h : D.HistoryRecord x N K) (k : ℕ)
    (q : D.HistoryBond N K k → selfAdjoint (Matrix n n ℂ)) (U : LevelField ι n D.L N K)
    (b : D.HistoryBond N K k) : unitary (Matrix n n ℂ) :=
  expUnitary ((Real.sqrt (x k))⁻¹ • q b) *
    Matrix.specialUnitaryGroup.toUnitary (D.localStripBackground x N K h k U b)

/-- **(II-58-37) is the inverse of the substitution on the zone** (YM3_main.tex L45409–45411,
L46374–46376: "the physical value is `Ψ_b^◇(e^{i g_k a′(b)}) V_k^{bg,loc}(b)`"): on a zone bond in
the domain of the strip coordinate, `x_k > 0`, the strip map of the zone reading of the stored
coordinate is the physical field, `Ψ_{H_b}(e^{i g_k 𝔮_k(b)}) V_k^{bg,loc◇}(b) = V_k(b)`. -/
theorem stripMap_zoneReading {h : D.HistoryRecord x N K} {k : ℕ} {U : LevelField ι n D.L N K}
    {b : D.HistoryBond N K k} (hx : 0 < x k) (hb : b ∈ D.stripZone x N K h k)
    (hd : D.stripCoordinateDefined x N K h k U b) :
    stripMap (D.bondCutoff x N K h k b) (D.stripShift x N K h k U b)
        (expUnitary ((Real.sqrt (x k))⁻¹ • D.storedCoordinate x N K h k U b)) *
      Matrix.specialUnitaryGroup.toUnitary (D.localStripBackground x N K h k U b) =
      Matrix.specialUnitaryGroup.toUnitary (D.blockField N K k U b) := by
  obtain ⟨-, -, -, hW, h1⟩ := hd
  have hs : Real.sqrt (x k) ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  rw [storedCoordinate, inv_smul_smul₀ hs, stripCoordinate, ite_eq_left hb]
  exact stripMap_expUnitary_stripMapInv_mul hW h1

/-- **On the plain zone the reading is the physical field** (YM3_main.tex L46377: "These agree on
`𝒵_1`"): `e^{i g_k 𝔮_k(b)} V_k^{bg,loc◇}(b) = V_k(b)` for `b ∈ 𝒵_1` in the domain, `x_k > 0`. -/
theorem zoneReading_eq_blockField_of_mem_plainZone {h : D.HistoryRecord x N K} {k : ℕ}
    {U : LevelField ι n D.L N K} {b : D.HistoryBond N K k} (hx : 0 < x k)
    (hb : b ∈ D.plainZone x N K h k) (hd : D.stripCoordinateDefined x N K h k U b) :
    D.zoneReading x N K h k (D.storedCoordinate x N K h k U) U b =
      Matrix.specialUnitaryGroup.toUnitary (D.blockField N K k U b) := by
  have hθ : D.bondCutoff x N K h k b = fun _ ↦ 1 :=
    D.bondCutoff_of_notMem x N K
      (Set.disjoint_right.1 (D.disjoint_cutoffZone_plainZone x N K h k) hb)
  have key := D.stripMap_zoneReading x N K hx (Or.inr hb) hd
  rwa [hθ, stripMap_of_eq_one _ rfl] at key

/-! ### Small fluctuations (lem II-26-71 at the step) -/

/-- **Lemma II-26-71 at the step** (YM3_main.tex L44518–44519): on a cutoff-zone bond in the
domain, `x_k > 0`, `δ_k > 0`, if the strip coordinate has norm `≤ 4δ_k/3` (and `< π`), it is the
fluctuation field: `𝒜_k(b) = 𝒜_k^{′◇}(b)`. -/
theorem fluctuationField_eq_stripCoordinate_of_le {h : D.HistoryRecord x N K} {k : ℕ}
    {U : LevelField ι n D.L N K} {b : D.HistoryBond N K k} (hx : 0 < x k)
    (hδ : 0 < fluctuationThreshold D.A₀ D.A₁ D.p₀ (Real.sqrt (x k))⁻¹)
    (hb : b ∈ D.cutoffZone x N K h k) (hd : D.stripCoordinateDefined x N K h k U b)
    (hπ : ‖D.stripCoordinate x N K h k U b‖ < Real.pi)
    (hle : ‖D.stripCoordinate x N K h k U b‖ ≤
      4 * fluctuationThreshold D.A₀ D.A₁ D.p₀ (Real.sqrt (x k))⁻¹ / 3) :
    D.fluctuationField x N K h k U b = D.stripCoordinate x N K h k U b := by
  have hs : Real.sqrt (x k) ≠ 0 := (Real.sqrt_pos.2 hx).ne'
  have hbz : b ∈ D.stripZone x N K h k := Or.inl hb
  have key := D.stripSubstitution_storedCoordinate_of_mem x N K hx hbz hd
  rw [stripSubstitution, ite_eq_left hbz, storedCoordinate, inv_smul_smul₀ hs,
    D.bondCutoff_of_mem x N K hb, stripChart_stripAngle_of_le hδ _ hπ hle] at key
  exact (smul_right_injective _ hs key).symm

end ConstructionData

end LatticeGauge.LargeField
