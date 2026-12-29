/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.BackgroundSystem
public import GibbsMeasure.Model.LatticeGauge.LargeField.StraighteningRadius
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.SeriesLog.ExpMul

/-!
# The inverse datum twist `B♮`

`YM3/YM3_main.tex` @5d883a6 (YM3), `sec:canonical-background` (L30091–30131): for a real
reference `U₀`, `W_{0,j} = 𝓜^j U₀` and `V₀ = M_{𝐁^♭} U₀`; at an outward row `c ∈ Γ_j` with outer
end point `z`, `θ_z(B) = 𝗏(W_{0,j-1}, B)(z)`, "its argument restricted to the interior
level-`(j-1)` bonds in `B(z)`", and (eq:background-inverse-twist)

`B♮(c) = i⁻¹ log [e^{iB(c)} V₀(c) θ_z(B) V₀(c)⁻¹]` (`z = c₊`),
`B♮(c) = i⁻¹ log [θ_z(B)⁻¹ e^{iB(c)}]` (`z = c₋`), and `B♮ = B` at the interior rows.

On the carrier (level `i` is YM3's level `j = K - i`):

* `referenceAverage L N K U₀ i`: `W_{0,K-i} = 𝓜^{K-i} U₀` on the links of level `i`, the complex
  iterate `complexLevelAverage`; its value at a row is the reference datum `V₀(c)`;
* `IsInteriorRow L N K Ω i b`: both end points of the level-`i` bond `b` are tops of level `i`
  (`levelSites`, YM3's `Λ_j`); an end point which is not a top is the outer end point
  (YM3 L20972–20975: "There is at most one outer endpoint");
* `twistRows L N K Ω B i z`: the level-`(i + 1)` form equal to the row field `B` on the interior
  rows of level `i + 1` inside the block of the level-`i` site `z`, `0` elsewhere;
* `endpointTwist L N K Ω U₀ B i z`: `θ_z(B) = 𝗏(W_{0,j-1}, twistRows)(z)` (`straighteningVertex`);
* `inverseDatumTwist L N K Ω U₀ B`: `B♮`, read through the traceless part;
  `inverseDatumTwistDefined`: the displayed logarithms, the logarithms of `𝗏`, and the reference
  averages it reads are defined.

Witness: at the flat reference and `B = 0` the twist vanishes and is defined
(`inverseDatumTwist_one_zero`, `inverseDatumTwistDefined_one_zero`).

The bound `sup|B♮| ≤ C_tw sup|B|` (L30113–30128): `norm_inverseDatumTwist_le` is its REDUCTION, with
`C_tw = 4 (1 + κ)` on `(1 + κ) sup|B| ≤ 1/8`, to the two facts the proof reads: `θ_z(B) = e^{iζ}`
with `|ζ| ≤ κ sup|B|` (L30117–30118) and the unitarity of `V₀(c)` at a real reference;
`norm_inverseDatumTwist_one_le` is its instance at the flat reference, `C_tw = 4 (1 + κ_st)` on
`8 (1 + κ_st) sup|B| ≤ 1` (`exists_endpointTwist_one_eq_expUnit`: `θ_z(B) = e^{iζ}`,
`|ζ| ≤ κ_st sup|B|` for `sup|B| < r_st`). With special end point factors (`det θ_z(B) = 1`,
`#n ≤ 3`) the displayed logarithms are traceless, `e^{iB♮(c)}` is the displayed matrix
(`inverseDatumTwist_apply_of_final`, `inverseDatumTwist_apply_of_initial`) and the printed
`C_tw = 2 (1 + κ)` holds (`norm_inverseDatumTwist_le_of_det`).

The seam twist `β^♮` of eq:critical-seam-twist (L28074–28082) is `datumTwist`; the twist fixes the
interior rows, so `θ_z(B♮) = θ_z(B)` (`endpointTwist_inverseDatumTwist`), and `(B♮)^♮ = B`
(`datumTwist_inverseDatumTwist`, reduced to `hζ`, `hdet`, `hV` in
`datumTwist_inverseDatumTwist_of_expUnit`; L30127–30131). The instances at a special unitary
reference (`hζ`, `hdet`, `hV` from the local unitary gauges of I-87-84 under curvature provisos)
are in `AccumulatedTopFactor`, with reality at real `B`
(`star_inverseDatumTwist_of_specialUnitary`).
NOT here (owed, lgt Divergences YM3-CRITICAL-BACKGROUND): holomorphy on the ball `sup|B| < r_tw`
(L30113–30131).
-/

@[expose] public section

open Finset NormedSpace

namespace LatticeGauge.LargeField

open scoped Matrix.Norms.L2Operator

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]
variable (L N K : ℕ) [NeZero L] [NeZero N]

/-- **The reference averages** `W_{0,K-i} = 𝓜^{K-i} U₀` on the links of level `i ≤ K` (YM3
L30093–30094: `W_{0,j} = 𝓜^j U₀`, `V₀ = M_{𝐁^♭} U₀`), the complex iterate `complexLevelAverage`
of the bare reference. -/
noncomputable def referenceAverage (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    {i : ℕ} (h : i ≤ K) : LatticeLink (ι → ZMod (towerSize L N i)) ι → (Matrix n n ℂ)ˣ :=
  complexLevelAverage L N i (K - i)
    (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ)
      (towerSize_eq_add_sub L N K h)) U₀)

/-- **The domain of the reference averages** at a link of level `i` (`complexLevelAverageDefined`,
YM3 L1219–1230). -/
def referenceAverageDefined (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    {i : ℕ} (h : i ≤ K) (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) : Prop :=
  complexLevelAverageDefined (Matrix n n ℂ) L N i (K - i)
    (cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ)
      (towerSize_eq_add_sub L N K h)) U₀) c

/-- **An interior row** of level `i` (YM3 L23823–23825): both end points of the level-`i` bond are
tops of level `i` (`levelSites`, YM3's `Λ_{K-i}`). -/
def IsInteriorRow (Ω : ℕ → Finset (BareSite ι L N K)) (i : ℕ)
    (b : LatticeLink (ι → ZMod (towerSize L N i)) ι) : Prop :=
  b.site ∈ levelSites L N K Ω i ∧ b.site + Pi.single b.dir 1 ∈ levelSites L N K Ω i

open Classical in
/-- **The interior rows of the next finer level inside a block** (YM3 L30101–30102: the argument
of `θ_z` "is restricted to the interior level-`(j-1)` bonds in `B(z)`"): the level-`(i + 1)` form
equal to the row field `B` on the rows of level `i + 1 < K + 1` which are interior and have both
end points in the block of the level-`i` site `z`, and `0` elsewhere. -/
noncomputable def twistRows (Ω : ℕ → Finset (BareSite ι L N K))
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) {i : ℕ} (hi : i < K)
    (z : ι → ZMod (towerSize L N i)) : Form ι n (ι → ZMod (towerSize L N (i + 1))) := fun b ↦
  if hb : b ∈ reducedRows L N K Ω ⟨i + 1, Nat.succ_lt_succ hi⟩ ∧
      IsInteriorRow L N K Ω (i + 1) b ∧
      torusBlockIndex L (towerSize L N i) b.site = z ∧
      torusBlockIndex L (towerSize L N i) (b.site + Pi.single b.dir 1) = z then
    B ⟨⟨i + 1, Nat.succ_lt_succ hi⟩, ⟨b, hb.1⟩⟩
  else 0

/-- **The end point factor** `θ_z(B) = 𝗏(W_{0,j-1}, B)(z)` (YM3 L30099–30102) at a level-`i` site
`z`, `i < K`: the straightening vertex of the reference average of level `i + 1` and the interior
rows of level `i + 1` in the block of `z`. -/
noncomputable def endpointTwist (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) {i : ℕ} (hi : i < K)
    (z : ι → ZMod (towerSize L N i)) : (Matrix n n ℂ)ˣ :=
  straighteningVertex L (towerSize L N i) (referenceAverage L N K U₀ (Nat.succ_le_of_lt hi))
    (twistRows L N K Ω B hi z) z

open Classical in
/-- **The inverse datum twist** `B♮` (eq:background-inverse-twist, YM3 L30107–30112): at a row `c`
of level `i < K` (YM3's level `j = K - i ≥ 1`) whose final point `z = c₊` is not a top,
`i⁻¹ log [e^{iB(c)} V₀(c) θ_z(B) V₀(c)⁻¹]`; else, if its initial point `z = c₋` is not a top,
`i⁻¹ log [θ_z(B)⁻¹ e^{iB(c)}]`; `B(c)` at the interior rows. `V₀(c)` is the reference datum
`referenceAverage`, `log` the series, read through the traceless part. -/
noncomputable def inverseDatumTwist (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) :
    RowIndex (reducedRows L N K Ω) → tracelessSubmodule n := fun c ↦
  if hi : (c.1 : ℕ) < K then
    if c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 then
      toTraceless n ((-Complex.I) • seriesLog ℂ
        ((expUnit (Complex.I • (B c : Matrix n n ℂ)) *
          referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 *
            endpointTwist L N K Ω U₀ B hi (c.2.1.site + Pi.single c.2.1.dir 1) *
              (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1)⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
    else if c.2.1.site ∉ levelSites L N K Ω c.1 then
      toTraceless n ((-Complex.I) • seriesLog ℂ
        (((endpointTwist L N K Ω U₀ B hi c.2.1.site)⁻¹ *
          expUnit (Complex.I • (B c : Matrix n n ℂ)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
    else B c
  else B c

/-- **The domain of the inverse datum twist** (rs113 (3.2): "The displayed logarithms and every
underlying average occur in `inverseDatumTwistDefined`"): at every row `c` of level `i < K` with
an end point `z` which is not a top, the reference datum `V₀(c)` and the reference averages of
level `i + 1` on the bonds of the block of `z` are defined, the logarithms of `θ_z(B)`
(`straighteningAngle`) have arguments within distance `1` of `1`, and so has the displayed
logarithm. -/
def inverseDatumTwistDefined (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) : Prop :=
  ∀ c : RowIndex (reducedRows L N K Ω), ∀ hi : (c.1 : ℕ) < K,
    ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
      Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
    referenceAverageDefined L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 ∧
    (∀ b : LatticeLink (ι → ZMod (towerSize L N (c.1 + 1))) ι,
      torusBlockIndex L (towerSize L N c.1) b.site = z →
        referenceAverageDefined L N K U₀ (Nat.succ_le_of_lt hi) b) ∧
    (∀ m ∈ (blockOffsets L : Finset (ι → ℤ)),
      ‖complexContourMean (Pi.single · 1)
          (expField (fun l ↦ (twistRows L N K Ω B hi z l : Matrix n n ℂ)) *
            referenceAverage L N K U₀ (Nat.succ_le_of_lt hi))
          (torusBlockCenter L (towerSize L N c.1) z) m *
        Ring.inverse (complexContourMean (Pi.single · 1)
          (referenceAverage L N K U₀ (Nat.succ_le_of_lt hi))
          (torusBlockCenter L (towerSize L N c.1) z) m) - 1‖ < 1) ∧
    (z = c.2.1.site + Pi.single c.2.1.dir 1 →
      ‖((expUnit (Complex.I • (B c : Matrix n n ℂ)) *
          referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 *
            endpointTwist L N K Ω U₀ B hi z *
              (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1)⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1) ∧
    (z = c.2.1.site →
      ‖(((endpointTwist L N K Ω U₀ B hi z)⁻¹ * expUnit (Complex.I • (B c : Matrix n n ℂ)) :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1)

section Witness

omit [Fintype ι] [LinearOrder ι] [NeZero L] [NeZero N] in
theorem cast_field_one {a b : ℕ} (h : a = b) :
    cast (congrArg (fun s : ℕ ↦ LatticeLink (ι → ZMod s) ι → (Matrix n n ℂ)ˣ) h) 1 = 1 := by
  subst h
  rfl

omit [NeZero L] [NeZero N] in
theorem referenceAverage_one {i : ℕ} (h : i ≤ K) :
    referenceAverage (ι := ι) (n := n) L N K 1 h = 1 := by
  unfold referenceAverage
  rw [cast_field_one (towerSize_eq_add_sub L N K h)]
  exact complexLevelAverage_one _ _

omit [NeZero L] [NeZero N] in
theorem referenceAverageDefined_one {i : ℕ} (h : i ≤ K)
    (c : LatticeLink (ι → ZMod (towerSize L N i)) ι) :
    referenceAverageDefined (ι := ι) (n := n) L N K 1 h c := by
  unfold referenceAverageDefined
  rw [cast_field_one (towerSize_eq_add_sub L N K h)]
  exact complexLevelAverageDefined_one _ _ _

omit [DecidableEq n] in
theorem twistRows_zero (Ω : ℕ → Finset (BareSite ι L N K)) {i : ℕ} (hi : i < K)
    (z : ι → ZMod (towerSize L N i)) : twistRows (n := n) L N K Ω 0 hi z = 0 := by
  funext b
  unfold twistRows
  split_ifs <;> rfl

theorem endpointTwist_one_zero (Ω : ℕ → Finset (BareSite ι L N K)) {i : ℕ} (hi : i < K)
    (z : ι → ZMod (towerSize L N i)) : endpointTwist (n := n) L N K Ω 1 0 hi z = 1 := by
  unfold endpointTwist
  rw [referenceAverage_one, twistRows_zero]
  exact straighteningVertex_one_zero _ _ _

/-- **Witness: at the flat reference the twist of `B = 0` vanishes.** -/
theorem inverseDatumTwist_one_zero (Ω : ℕ → Finset (BareSite ι L N K)) :
    inverseDatumTwist (n := n) L N K Ω 1 0 = 0 := by
  funext c
  unfold inverseDatumTwist
  split_ifs with h1 h2 h3 <;>
    simp [endpointTwist_one_zero, referenceAverage_one, expUnit_zero, seriesLog_one]

/-- **Witness of the domain of the twist**: the flat reference and `B = 0`. -/
theorem inverseDatumTwistDefined_one_zero (Ω : ℕ → Finset (BareSite ι L N K)) :
    inverseDatumTwistDefined (n := n) L N K Ω 1 0 := by
  intro c hi z _ _
  refine ⟨referenceAverageDefined_one L N K _ _, fun b _ ↦ referenceAverageDefined_one L N K _ _,
    fun m _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [twistRows_zero]
    have h1 : expField (fun _ : LatticeLink (ι → ZMod (towerSize L N (c.1 + 1))) ι ↦
        (0 : Matrix n n ℂ)) = 1 := expField_zero
    have h2 : complexContourMean (Pi.single · 1)
        (referenceAverage (n := n) L N K 1 (Nat.succ_le_of_lt hi))
        (torusBlockCenter L (towerSize L N c.1) z) m = 1 := by
      rw [referenceAverage_one]
      exact complexContourMean_one _ _ _
    simp [h1, h2]
  · simp [endpointTwist_one_zero, referenceAverage_one, expUnit_zero]
  · simp [endpointTwist_one_zero, expUnit_zero]

end Witness

section Bound

/-- The rows read by `θ_z` are bounded by the row field: `sup |twistRows B z| ≤ sup |B|`. -/
theorem norm_twistRows_le (Ω : ℕ → Finset (BareSite ι L N K))
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) {i : ℕ} (hi : i < K)
    (z : ι → ZMod (towerSize L N i)) : ‖twistRows L N K Ω B hi z‖ ≤ ‖B‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg B)).2 fun b ↦ ?_
  unfold twistRows
  split_ifs
  · exact norm_le_pi_norm B _
  · rw [norm_zero]
    exact norm_nonneg B

/-- **Reduction of the bound `sup |B♮| ≤ C_tw sup |B|`** (YM3 L30113–30128) to the two facts its
proof reads, at one row `c`: at an end point `z` of `c` which is not a top, `θ_z(B) = e^{iζ}` with
`|ζ| ≤ κ sup |B|` (`hζ`, L30117–30118), and if the final point is not a top, the reference datum
`V₀(c)` is unitary (`hV`: `U₀` real; "unitary conjugation preserves this bound", L28092–28093).
If `(1 + κ) sup |B| ≤ 1/8`, then `|B♮(c)| ≤ 4 (1 + κ) sup |B|`: each displayed logarithm is that
of a product of two exponentials with exponent norms summing to at most `(1 + κ) sup |B|`
(`norm_seriesLog_exp_mul_exp_le`, L30119–30121), and the traceless part costs a factor `2`
(`norm_toTraceless_le`). The flat instance is `norm_inverseDatumTwist_one_le`; the instance at a
special unitary reference (`hζ` from the local unitary gauges of I-87-84, L28084–28093, under
curvature provisos) is `norm_inverseDatumTwist_le_of_specialUnitary`; with `det θ_z(B) = 1` the
printed `C_tw = 2 (1 + κ)` is `norm_inverseDatumTwist_apply_le_of_det`. -/
theorem norm_inverseDatumTwist_apply_le (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) {κ : ℝ} (hκ : 0 ≤ κ)
    (c : RowIndex (reducedRows L N K Ω))
    (hζ : ∀ hi : (c.1 : ℕ) < K, ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      ∃ ζ : Matrix n n ℂ, endpointTwist L N K Ω U₀ B hi z = expUnit (Complex.I • ζ) ∧
        ‖ζ‖ ≤ κ * ‖B‖)
    (hV : (c.1 : ℕ) < K → c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 →
      (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 : Matrix n n ℂ) ∈
        unitary (Matrix n n ℂ))
    (hB : (1 + κ) * ‖B‖ ≤ 1 / 8) :
    ‖inverseDatumTwist L N K Ω U₀ B c‖ ≤ 4 * (1 + κ) * ‖B‖ := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hBc : ‖(B c : Matrix n n ℂ)‖ ≤ ‖B‖ := norm_le_pi_norm B c
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg B
  have hI (X : Matrix n n ℂ) : ‖Complex.I • X‖ = ‖X‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  have key (X Y : Matrix n n ℂ) (hXY : ‖X‖ + ‖Y‖ ≤ (1 + κ) * ‖B‖) :
      ‖toTraceless n ((-Complex.I) • seriesLog ℂ (exp X * exp Y))‖ ≤ 4 * (1 + κ) * ‖B‖ := by
    have h := (norm_seriesLog_exp_mul_exp_le (hXY.trans hB)).2.2
    refine ((toTraceless n).le_opNorm _).trans ?_
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    calc ‖toTraceless n‖ * ‖seriesLog ℂ (exp X * exp Y)‖ ≤ 2 * (2 * (‖X‖ + ‖Y‖)) :=
          mul_le_mul norm_toTraceless_le h (norm_nonneg _) zero_le_two
      _ ≤ 4 * (1 + κ) * ‖B‖ := by linarith
  have hrest : ‖B c‖ ≤ 4 * (1 + κ) * ‖B‖ := by
    have : ‖B‖ ≤ 4 * (1 + κ) * ‖B‖ := le_mul_of_one_le_left hB0 (by linarith)
    exact hBc.trans this
  unfold inverseDatumTwist
  split_ifs with hi h1 h2
  · exact hrest
  · obtain ⟨ζ, hθ, hζB⟩ := hζ hi _ (Or.inl rfl) h2
    rw [hθ, Units.val_mul, coe_expUnit_inv, coe_expUnit]
    refine key _ _ ?_
    rw [norm_neg, hI, hI]
    linarith
  · obtain ⟨ζ, hθ, hζB⟩ := hζ hi _ (Or.inr rfl) h1
    set V := referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 with hVdef
    have hVu := hV hi h1
    have hinv : ((V⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = star (V : Matrix n n ℂ) :=
      calc ((V⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
            ((V⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
              ((V : Matrix n n ℂ) * star (V : Matrix n n ℂ)) := by
            rw [Unitary.mul_star_self_of_mem hVu, mul_one]
        _ = star (V : Matrix n n ℂ) := Units.inv_mul_cancel_left V _
    have e : ((expUnit (Complex.I • (B c : Matrix n n ℂ)) * V * expUnit (Complex.I • ζ) * V⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = exp (Complex.I • (B c : Matrix n n ℂ)) *
          exp ((V : Matrix n n ℂ) * (Complex.I • ζ) *
            ((V⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) := by
      rw [exp_units_conj]
      simp only [Units.val_mul, coe_expUnit, mul_assoc]
    rw [hθ, e]
    refine key _ _ ?_
    rw [hinv, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hVu),
      CStarRing.norm_mem_unitary_mul _ hVu, hI, hI]
    linarith
  · exact hrest

/-- **Reduction of `sup |B♮| ≤ C_tw sup |B|`** (YM3 L30113–30128) with `C_tw = 4 (1 + κ) ≥ 1`,
at every row, to `hζ` and `hV` of `norm_inverseDatumTwist_apply_le`. -/
theorem norm_inverseDatumTwist_le (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) {κ : ℝ} (hκ : 0 ≤ κ)
    (hζ : ∀ c : RowIndex (reducedRows L N K Ω), ∀ hi : (c.1 : ℕ) < K,
      ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      ∃ ζ : Matrix n n ℂ, endpointTwist L N K Ω U₀ B hi z = expUnit (Complex.I • ζ) ∧
        ‖ζ‖ ≤ κ * ‖B‖)
    (hV : ∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 →
      (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 : Matrix n n ℂ) ∈
        unitary (Matrix n n ℂ))
    (hB : (1 + κ) * ‖B‖ ≤ 1 / 8) :
    ‖inverseDatumTwist L N K Ω U₀ B‖ ≤ 4 * (1 + κ) * ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦
    norm_inverseDatumTwist_apply_le L N K Ω U₀ B hκ c (hζ c) (hV c) hB

/-- **`θ_z(B) = e^{iζ_z(B)}` with `|ζ_z(B)| ≤ κ_st sup |B|` at the flat reference** (YM3
L30117–30118 at `U₀ = 1`; lem:one-step-straightening, `oneStepStraightening_bounds` at `b = 0`):
for `sup |B| < r_st`, `ζ_z(B) = L^{-d} ∑_x ζ(1, twistRows B z)(z, x)`. -/
theorem exists_endpointTwist_one_eq_expUnit (Ω : ℕ → Finset (BareSite ι L N K))
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (hB : ‖B‖ < straighteningRadius (Fintype.card ι) L) {i : ℕ} (hi : i < K)
    (z : ι → ZMod (towerSize L N i)) :
    ∃ ζ : Matrix n n ℂ, endpointTwist L N K Ω 1 B hi z = expUnit (Complex.I • ζ) ∧
      ‖ζ‖ ≤ straighteningKappa (Fintype.card ι) L * ‖B‖ := by
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L * ‖B‖ :=
    mul_nonneg (inv_nonneg.2 (straighteningRadius_pos _ L).le) (norm_nonneg B)
  refine ⟨((L : ℝ) ^ Fintype.card ι)⁻¹ • ∑ m ∈ (blockOffsets L : Finset (ι → ℤ)),
    straighteningAngle L (towerSize L N i) 1 (twistRows L N K Ω B hi z) z m, ?_, ?_⟩
  · unfold endpointTwist
    rw [referenceAverage_one]
    rfl
  rcases isEmpty_or_nonempty n with hn | hn
  · rw [Subsingleton.elim (((L : ℝ) ^ Fintype.card ι)⁻¹ • _) (0 : Matrix n n ℂ), norm_zero]
    exact hκ
  have ha := (norm_twistRows_le L N K Ω B hi z).trans_lt hB
  have hb : ‖(0 : Form ι n (ι → ZMod (L * towerSize L N i)))‖ <
      straighteningRadius (Fintype.card ι) L := by
    rw [norm_zero]
    exact straighteningRadius_pos _ L
  have h := (oneStepStraightening_bounds L hb ha).2.1 z
  have h1 : (expField fun l ↦ ((0 : Form ι n (ι → ZMod (L * towerSize L N i))) l :
      Matrix n n ℂ)) = 1 := by
    simpa using expField_zero_form_mul L (n := n) (N := towerSize L N i) 1
  rw [h1] at h
  exact norm_inv_pow_smul_sum_blockOffsets_le hκ fun m hm ↦
    ((h m hm).trans (min_le_right _ _)).trans
      (mul_le_mul_of_nonneg_left (norm_twistRows_le L N K Ω B hi z)
        (inv_nonneg.2 (straighteningRadius_pos _ L).le))

/-- **`sup |B♮| ≤ C_tw sup |B|` at the flat reference** (YM3 L30113–30128 at `U₀ = 1`):
`C_tw = 4 (1 + κ_st) ≥ 1` on `8 (1 + κ_st) sup |B| ≤ 1` (the ball `sup |B| < r_tw` for
`r_tw = 1/(8 (1 + κ_st))`, inside `sup |B| < r_st/8` since `κ_st = r_st⁻¹`). -/
theorem norm_inverseDatumTwist_one_le (Ω : ℕ → Finset (BareSite ι L N K))
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (hB : 8 * (1 + straighteningKappa (Fintype.card ι) L) * ‖B‖ ≤ 1) :
    ‖inverseDatumTwist L N K Ω 1 B‖ ≤ 4 * (1 + straighteningKappa (Fintype.card ι) L) * ‖B‖ := by
  have hr := straighteningRadius_pos (Fintype.card ι) L
  have hκ : 0 ≤ straighteningKappa (Fintype.card ι) L := inv_nonneg.2 hr.le
  have hκr : straighteningKappa (Fintype.card ι) L * straighteningRadius (Fintype.card ι) L = 1 :=
    inv_mul_cancel₀ hr.ne'
  have hlt : ‖B‖ < straighteningRadius (Fintype.card ι) L := by
    by_contra hge
    have := mul_le_mul_of_nonneg_left (not_lt.1 hge) hκ
    nlinarith [norm_nonneg B]
  refine norm_inverseDatumTwist_le L N K Ω 1 B hκ
    (fun c hi z _ _ ↦ exists_endpointTwist_one_eq_expUnit L N K Ω B hlt hi z)
    (fun c _ _ ↦ ?_) (by linarith)
  rw [referenceAverage_one]
  exact one_mem _

end Bound

/-! ### Special end point factors: `e^{iB♮(c)}` is the displayed matrix -/

section Special

/-- **The logarithm of a special matrix near `1`** (`#n ≤ 3`): for `‖X - 1‖ < 1` and
`det X = 1`, `tr log X = 0` (`Matrix.trace_seriesLog_eq_zero_of_det_eq_one`), so the traceless
part fixes `i⁻¹ log X`, and `e^{i (i⁻¹ log X)} = X` (`exp_seriesLog`). -/
theorem coe_toTraceless_neg_I_smul_seriesLog {X : Matrix n n ℂ} (hX : ‖X - 1‖ < 1)
    (hdet : X.det = 1) (hn : Fintype.card n < 4) :
    (toTraceless n ((-Complex.I) • seriesLog ℂ X) : Matrix n n ℂ) =
        (-Complex.I) • seriesLog ℂ X ∧
      ((expUnit (Complex.I • (toTraceless n ((-Complex.I) • seriesLog ℂ X) : Matrix n n ℂ)) :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = X := by
  have htr : ((-Complex.I) • seriesLog ℂ X).trace = 0 := by
    rw [Matrix.trace_smul, Matrix.trace_seriesLog_eq_zero_of_det_eq_one hX hdet hn, smul_zero]
  have h1 : (toTraceless n ((-Complex.I) • seriesLog ℂ X) : Matrix n n ℂ) =
      (-Complex.I) • seriesLog ℂ X := by
    rw [coe_toTraceless, Matrix.tracelessPartCLM_of_trace_eq_zero htr]
  refine ⟨h1, ?_⟩
  rw [coe_expUnit, h1, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  exact exp_seriesLog hX

/-- `det e^{iY} = 1` for a traceless `Y`. -/
theorem det_coe_expUnit_I_smul_eq_one {Y : Matrix n n ℂ} (hY : Y.trace = 0) :
    ((expUnit (Complex.I • Y) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
  rw [coe_expUnit, Matrix.det_exp_l2Op, Matrix.trace_smul, hY, smul_zero, Complex.exp_zero]

/-- `det (e^{iY} V θ V⁻¹) = 1` for a traceless `Y` and a special unit `θ`. -/
theorem det_coe_expUnit_mul_conj_eq_one {Y : Matrix n n ℂ} (hY : Y.trace = 0)
    (V : (Matrix n n ℂ)ˣ) {θ : (Matrix n n ℂ)ˣ} (hθ : (θ : Matrix n n ℂ).det = 1) :
    ((expUnit (Complex.I • Y) * V * θ * V⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
  have hV : (V : Matrix n n ℂ).det * ((V⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
    rw [← Matrix.det_mul, Units.mul_inv, Matrix.det_one]
  rw [Units.val_mul, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_mul, det_coe_expUnit_I_smul_eq_one hY, hθ, one_mul, mul_one, hV]

/-- **`e^{iB♮(c)}` at an outward row whose final point is not a top** (eq:background-inverse-twist,
YM3 L30107–30112; `#n ≤ 3`): if `θ_z(B)` is special, `z = c₊`, and the displayed matrix
`X = e^{iB(c)} V₀(c) θ_z(B) V₀(c)⁻¹` is within `1` of `1`, then `B♮(c) = i⁻¹ log X` (the traceless
projection is the identity) and `e^{iB♮(c)} = X`. -/
theorem inverseDatumTwist_apply_of_final (hn : Fintype.card n < 4)
    (Ω : ℕ → Finset (BareSite ι L N K)) (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (c : RowIndex (reducedRows L N K Ω)) (hi : (c.1 : ℕ) < K)
    (h1 : c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1)
    (hdet : (endpointTwist L N K Ω U₀ B hi (c.2.1.site + Pi.single c.2.1.dir 1) :
      Matrix n n ℂ).det = 1)
    (hX : ‖((expUnit (Complex.I • (B c : Matrix n n ℂ)) *
          referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 *
            endpointTwist L N K Ω U₀ B hi (c.2.1.site + Pi.single c.2.1.dir 1) *
              (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1)⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1) :
    (inverseDatumTwist L N K Ω U₀ B c : Matrix n n ℂ) = (-Complex.I) • seriesLog ℂ
      ((expUnit (Complex.I • (B c : Matrix n n ℂ)) *
          referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 *
            endpointTwist L N K Ω U₀ B hi (c.2.1.site + Pi.single c.2.1.dir 1) *
              (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1)⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∧
    expUnit (Complex.I • (inverseDatumTwist L N K Ω U₀ B c : Matrix n n ℂ)) =
      expUnit (Complex.I • (B c : Matrix n n ℂ)) *
        referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 *
          endpointTwist L N K Ω U₀ B hi (c.2.1.site + Pi.single c.2.1.dir 1) *
            (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1)⁻¹ := by
  have hD := det_coe_expUnit_mul_conj_eq_one (B c).2
    (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1) hdet
  have h := coe_toTraceless_neg_I_smul_seriesLog hX hD hn
  have e : inverseDatumTwist L N K Ω U₀ B c = toTraceless n ((-Complex.I) • seriesLog ℂ
      ((expUnit (Complex.I • (B c : Matrix n n ℂ)) *
          referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 *
            endpointTwist L N K Ω U₀ B hi (c.2.1.site + Pi.single c.2.1.dir 1) *
              (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1)⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) := by
    unfold inverseDatumTwist
    rw [dite_eq_left hi, ite_eq_left h1]
  rw [e]
  exact ⟨h.1, Units.ext h.2⟩

/-- **`e^{iB♮(c)}` at an outward row whose initial point is the outer end point**
(eq:background-inverse-twist, YM3 L30107–30112; `#n ≤ 3`): if the final point is a top, `z = c₋`
is not, `θ_z(B)` is special and `X = θ_z(B)⁻¹ e^{iB(c)}` is within `1` of `1`, then
`B♮(c) = i⁻¹ log X` and `e^{iB♮(c)} = X`. -/
theorem inverseDatumTwist_apply_of_initial (hn : Fintype.card n < 4)
    (Ω : ℕ → Finset (BareSite ι L N K)) (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (c : RowIndex (reducedRows L N K Ω)) (hi : (c.1 : ℕ) < K)
    (h1 : c.2.1.site + Pi.single c.2.1.dir 1 ∈ levelSites L N K Ω c.1)
    (h2 : c.2.1.site ∉ levelSites L N K Ω c.1)
    (hdet : (endpointTwist L N K Ω U₀ B hi c.2.1.site : Matrix n n ℂ).det = 1)
    (hX : ‖(((endpointTwist L N K Ω U₀ B hi c.2.1.site)⁻¹ *
          expUnit (Complex.I • (B c : Matrix n n ℂ)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1) :
    (inverseDatumTwist L N K Ω U₀ B c : Matrix n n ℂ) = (-Complex.I) • seriesLog ℂ
      (((endpointTwist L N K Ω U₀ B hi c.2.1.site)⁻¹ *
          expUnit (Complex.I • (B c : Matrix n n ℂ)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) ∧
    expUnit (Complex.I • (inverseDatumTwist L N K Ω U₀ B c : Matrix n n ℂ)) =
      (endpointTwist L N K Ω U₀ B hi c.2.1.site)⁻¹ *
        expUnit (Complex.I • (B c : Matrix n n ℂ)) := by
  have hD : (((endpointTwist L N K Ω U₀ B hi c.2.1.site)⁻¹ *
      expUnit (Complex.I • (B c : Matrix n n ℂ)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ).det = 1 := by
    have hinv := congrArg Matrix.det (Units.mul_inv (endpointTwist L N K Ω U₀ B hi c.2.1.site))
    rw [Matrix.det_mul, hdet, one_mul, Matrix.det_one] at hinv
    rw [Units.val_mul, Matrix.det_mul, hinv, det_coe_expUnit_I_smul_eq_one (B c).2, one_mul]
  have h := coe_toTraceless_neg_I_smul_seriesLog hX hD hn
  have e : inverseDatumTwist L N K Ω U₀ B c = toTraceless n ((-Complex.I) • seriesLog ℂ
      (((endpointTwist L N K Ω U₀ B hi c.2.1.site)⁻¹ *
          expUnit (Complex.I • (B c : Matrix n n ℂ)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) := by
    unfold inverseDatumTwist
    rw [dite_eq_left hi, ite_eq_right (not_not.2 h1), ite_eq_left h2]
  rw [e]
  exact ⟨h.1, Units.ext h.2⟩

/-- **The displayed matrix `e^{iY} V e^{iζ} V⁻¹` at a unitary `V`** (YM3 L30117–30121): for
`‖Y‖ + ‖ζ‖ ≤ 1/8` it is within `1/7` of `1` and its logarithm is at most `2 (‖Y‖ + ‖ζ‖)`
(unitary conjugation and `norm_seriesLog_exp_mul_exp_le`). -/
theorem norm_seriesLog_expUnit_mul_conj_le {Y ζ : Matrix n n ℂ} {V : (Matrix n n ℂ)ˣ}
    (hV : (V : Matrix n n ℂ) ∈ unitary (Matrix n n ℂ)) (h : ‖Y‖ + ‖ζ‖ ≤ 1 / 8) :
    ‖((expUnit (Complex.I • Y) * V * expUnit (Complex.I • ζ) * V⁻¹ : (Matrix n n ℂ)ˣ) :
        Matrix n n ℂ) - 1‖ < 1 ∧
      ‖seriesLog ℂ ((expUnit (Complex.I • Y) * V * expUnit (Complex.I • ζ) * V⁻¹ :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ ≤ 2 * (‖Y‖ + ‖ζ‖) := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hinv : ((V⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) = star (V : Matrix n n ℂ) :=
    calc ((V⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
          ((V⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
            ((V : Matrix n n ℂ) * star (V : Matrix n n ℂ)) := by
          rw [Unitary.mul_star_self_of_mem hV, mul_one]
      _ = star (V : Matrix n n ℂ) := Units.inv_mul_cancel_left V _
  have e : ((expUnit (Complex.I • Y) * V * expUnit (Complex.I • ζ) * V⁻¹ : (Matrix n n ℂ)ˣ) :
      Matrix n n ℂ) = exp (Complex.I • Y) * exp ((V : Matrix n n ℂ) * (Complex.I • ζ) *
        ((V⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) := by
    rw [exp_units_conj]
    simp only [Units.val_mul, coe_expUnit, mul_assoc]
  have hs : ‖Complex.I • Y‖ + ‖(V : Matrix n n ℂ) * (Complex.I • ζ) *
      ((V⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ)‖ = ‖Y‖ + ‖ζ‖ := by
    rw [hinv, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hV),
      CStarRing.norm_mem_unitary_mul _ hV, norm_smul, norm_smul, Complex.norm_I, one_mul,
      one_mul]
  have h' := norm_seriesLog_exp_mul_exp_le (hs.trans_le h)
  rw [e]
  exact ⟨h'.1.trans_lt (by norm_num), h'.2.2.trans_eq (by rw [hs])⟩

/-- **Reduction of `sup |B♮| ≤ C_tw sup |B|` with the printed `C_tw = 2 (1 + κ)`** (YM3
L30113–30128, `#n ≤ 3`): under `hζ`, `hV` of `norm_inverseDatumTwist_apply_le` and the
speciality of the end point factors (`hdet`: `det θ_z(B) = 1`, lem:one-step-straightening's
"`𝗏` is `Gᶜ`-valued"), the displayed logarithms are traceless
(`inverseDatumTwist_apply_of_final`, `inverseDatumTwist_apply_of_initial`), so no factor `2` is
lost to the traceless part: on `(1 + κ) sup |B| ≤ 1/8`, `|B♮(c)| ≤ 2 (1 + κ) sup |B|`. -/
theorem norm_inverseDatumTwist_apply_le_of_det (hn : Fintype.card n < 4)
    (Ω : ℕ → Finset (BareSite ι L N K)) (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) {κ : ℝ} (hκ : 0 ≤ κ)
    (c : RowIndex (reducedRows L N K Ω))
    (hζ : ∀ hi : (c.1 : ℕ) < K, ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      ∃ ζ : Matrix n n ℂ, endpointTwist L N K Ω U₀ B hi z = expUnit (Complex.I • ζ) ∧
        ‖ζ‖ ≤ κ * ‖B‖)
    (hdet : ∀ hi : (c.1 : ℕ) < K, ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      (endpointTwist L N K Ω U₀ B hi z : Matrix n n ℂ).det = 1)
    (hV : (c.1 : ℕ) < K → c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 →
      (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 : Matrix n n ℂ) ∈
        unitary (Matrix n n ℂ))
    (hB : (1 + κ) * ‖B‖ ≤ 1 / 8) :
    ‖inverseDatumTwist L N K Ω U₀ B c‖ ≤ 2 * (1 + κ) * ‖B‖ := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hBc : ‖(B c : Matrix n n ℂ)‖ ≤ ‖B‖ := norm_le_pi_norm B c
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg B
  have hI (X : Matrix n n ℂ) : ‖Complex.I • X‖ = ‖X‖ := by
    rw [norm_smul, Complex.norm_I, one_mul]
  have key (X Y : Matrix n n ℂ) (hXY : ‖X‖ + ‖Y‖ ≤ (1 + κ) * ‖B‖) :
      ‖exp X * exp Y - 1‖ < 1 ∧
        ‖(-Complex.I) • seriesLog ℂ (exp X * exp Y)‖ ≤ 2 * (1 + κ) * ‖B‖ := by
    have h := norm_seriesLog_exp_mul_exp_le (hXY.trans hB)
    refine ⟨h.1.trans_lt (by norm_num), ?_⟩
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    linarith [h.2.2]
  have hrest : ‖B c‖ ≤ 2 * (1 + κ) * ‖B‖ := by
    have : ‖B‖ ≤ 2 * (1 + κ) * ‖B‖ := le_mul_of_one_le_left hB0 (by linarith)
    exact hBc.trans this
  by_cases hi : (c.1 : ℕ) < K
  swap
  · unfold inverseDatumTwist
    rw [dite_eq_right hi]
    exact hrest
  by_cases h1 : c.2.1.site + Pi.single c.2.1.dir 1 ∈ levelSites L N K Ω c.1
  · by_cases h2 : c.2.1.site ∈ levelSites L N K Ω c.1
    · unfold inverseDatumTwist
      rw [dite_eq_left hi, ite_eq_right (not_not.2 h1), ite_eq_right (not_not.2 h2)]
      exact hrest
    obtain ⟨ζ, hθ, hζB⟩ := hζ hi _ (Or.inl rfl) h2
    have e : (((endpointTwist L N K Ω U₀ B hi c.2.1.site)⁻¹ *
        expUnit (Complex.I • (B c : Matrix n n ℂ)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) =
          exp (-(Complex.I • ζ)) * exp (Complex.I • (B c : Matrix n n ℂ)) := by
      rw [hθ, Units.val_mul, coe_expUnit_inv, coe_expUnit]
    have hk := key (-(Complex.I • ζ)) (Complex.I • (B c : Matrix n n ℂ)) (by
      rw [norm_neg, hI, hI]
      linarith)
    rw [← e] at hk
    have h := inverseDatumTwist_apply_of_initial L N K hn Ω U₀ B c hi h1 h2
      (hdet hi _ (Or.inl rfl) h2) hk.1
    change ‖(inverseDatumTwist L N K Ω U₀ B c : Matrix n n ℂ)‖ ≤ _
    rw [h.1]
    exact hk.2
  obtain ⟨ζ, hθ, hζB⟩ := hζ hi _ (Or.inr rfl) h1
  have hk := norm_seriesLog_expUnit_mul_conj_le (Y := (B c : Matrix n n ℂ)) (ζ := ζ)
    (hV hi h1) (by linarith)
  rw [← hθ] at hk
  have h := inverseDatumTwist_apply_of_final L N K hn Ω U₀ B c hi h1
    (hdet hi _ (Or.inr rfl) h1) hk.1
  change ‖(inverseDatumTwist L N K Ω U₀ B c : Matrix n n ℂ)‖ ≤ _
  rw [h.1, norm_smul, norm_neg, Complex.norm_I, one_mul]
  linarith [hk.2]

/-- **Reduction of `sup |B♮| ≤ 2 (1 + κ) sup |B|`** (YM3 L30113–30128, `#n ≤ 3`) at every row, to
`hζ`, `hdet` and `hV` of `norm_inverseDatumTwist_apply_le_of_det`. -/
theorem norm_inverseDatumTwist_le_of_det (hn : Fintype.card n < 4)
    (Ω : ℕ → Finset (BareSite ι L N K)) (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) {κ : ℝ} (hκ : 0 ≤ κ)
    (hζ : ∀ c : RowIndex (reducedRows L N K Ω), ∀ hi : (c.1 : ℕ) < K,
      ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      ∃ ζ : Matrix n n ℂ, endpointTwist L N K Ω U₀ B hi z = expUnit (Complex.I • ζ) ∧
        ‖ζ‖ ≤ κ * ‖B‖)
    (hdet : ∀ c : RowIndex (reducedRows L N K Ω), ∀ hi : (c.1 : ℕ) < K,
      ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      (endpointTwist L N K Ω U₀ B hi z : Matrix n n ℂ).det = 1)
    (hV : ∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 →
      (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 : Matrix n n ℂ) ∈
        unitary (Matrix n n ℂ))
    (hB : (1 + κ) * ‖B‖ ≤ 1 / 8) :
    ‖inverseDatumTwist L N K Ω U₀ B‖ ≤ 2 * (1 + κ) * ‖B‖ :=
  (pi_norm_le_iff_of_nonneg (by positivity)).2 fun c ↦
    norm_inverseDatumTwist_apply_le_of_det L N K hn Ω U₀ B hκ c (hζ c) (hdet c) (hV c) hB

end Special

/-! ### The seam twist `β^♮` and the involution `(B♮)^♮ = B` -/

section SeamTwist

open Classical in
/-- **The seam twist** `β^♮` (eq:critical-seam-twist, YM3 L28074–28082): unchanged at the interior
rows (and at the rows of level `K`); at a row `c` of level `i < K` whose final point `z = c₊` is not
a top, `(e^{iβ^♮} V₀)(c) = e^{iβ(c)} V₀(c) θ_z(β)⁻¹`; else, if its initial point `z = c₋` is not a
top, `(e^{iβ^♮} V₀)(c) = θ_z(β) e^{iβ(c)} V₀(c)`. "Each matrix whose logarithm occurs in
eq:critical-seam-twist, after multiplication by `V₀(c)⁻¹`" (L28094–28096): `β^♮(c)` is
`i⁻¹ log [e^{iβ(c)} V₀(c) θ_z(β)⁻¹ V₀(c)⁻¹]`, resp. `i⁻¹ log [θ_z(β) e^{iβ(c)}]`, `log` the
series, read through the traceless part as in `inverseDatumTwist`. -/
noncomputable def datumTwist (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (β : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) :
    RowIndex (reducedRows L N K Ω) → tracelessSubmodule n := fun c ↦
  if hi : (c.1 : ℕ) < K then
    if c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 then
      toTraceless n ((-Complex.I) • seriesLog ℂ
        ((expUnit (Complex.I • (β c : Matrix n n ℂ)) *
          referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 *
            (endpointTwist L N K Ω U₀ β hi (c.2.1.site + Pi.single c.2.1.dir 1))⁻¹ *
              (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1)⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
    else if c.2.1.site ∉ levelSites L N K Ω c.1 then
      toTraceless n ((-Complex.I) • seriesLog ℂ
        ((endpointTwist L N K Ω U₀ β hi c.2.1.site *
          expUnit (Complex.I • (β c : Matrix n n ℂ)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))
    else β c
  else β c

/-- **Witness: at the flat reference the seam twist of `β = 0` vanishes.** -/
theorem datumTwist_one_zero (Ω : ℕ → Finset (BareSite ι L N K)) :
    datumTwist (n := n) L N K Ω 1 0 = 0 := by
  funext c
  unfold datumTwist
  split_ifs with h1 h2 h3 <;>
    simp [endpointTwist_one_zero, referenceAverage_one, expUnit_zero, seriesLog_one]

/-- The interior rows of the twist: `B♮ = B` at a row of level `< K` whose end points are tops. -/
theorem inverseDatumTwist_apply_of_isInteriorRow (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (c : RowIndex (reducedRows L N K Ω)) (hc : IsInteriorRow L N K Ω c.1 c.2.1) :
    inverseDatumTwist L N K Ω U₀ B c = B c := by
  unfold inverseDatumTwist
  by_cases hi : (c.1 : ℕ) < K
  · rw [dite_eq_left hi, ite_eq_right (not_not.2 hc.2), ite_eq_right (not_not.2 hc.1)]
  · rw [dite_eq_right hi]

/-- **`θ_z(B♮) = θ_z(B)`** (YM3 L30127–30128: "Since the twist fixes interior rows,
`θ_z(B♮) = θ_z(B)`"): the rows read by `θ_z` are interior. -/
theorem twistRows_inverseDatumTwist (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) {i : ℕ} (hi : i < K)
    (z : ι → ZMod (towerSize L N i)) :
    twistRows L N K Ω (inverseDatumTwist L N K Ω U₀ B) hi z = twistRows L N K Ω B hi z := by
  funext b
  unfold twistRows
  split_ifs with hb
  · exact inverseDatumTwist_apply_of_isInteriorRow L N K Ω U₀ B _ hb.2.1
  · rfl

theorem endpointTwist_inverseDatumTwist (Ω : ℕ → Finset (BareSite ι L N K))
    (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) {i : ℕ} (hi : i < K)
    (z : ι → ZMod (towerSize L N i)) :
    endpointTwist L N K Ω U₀ (inverseDatumTwist L N K Ω U₀ B) hi z =
      endpointTwist L N K Ω U₀ B hi z := by
  unfold endpointTwist
  rw [twistRows_inverseDatumTwist]

/-- **The involution `(B♮)^♮ = B`** (YM3 L30127–30131: "Since the twist fixes interior rows,
`θ_z(B♮) = θ_z(B)`; substituting in eq:critical-seam-twist shows `(B♮)^♮ = B` whenever both
arguments belong to the indicated balls"; `#n ≤ 3`): if the end point factors `θ_z(B)` are special
(`hdet`), the displayed matrices of eq:background-inverse-twist are within `1` of `1` (`hXf`,
`hXi`) and `sup |B| < log 2`, then the seam twist of `B♮` is `B`: `e^{iB♮(c)}` is the displayed
matrix (`inverseDatumTwist_apply_of_final`, `inverseDatumTwist_apply_of_initial`),
`θ_z(B♮) = θ_z(B)` (`endpointTwist_inverseDatumTwist`), so the seam matrix is `e^{iB(c)}`, and
`log e^{iB(c)} = iB(c)` (`seriesLog_exp`). -/
theorem datumTwist_inverseDatumTwist (hn : Fintype.card n < 4)
    (Ω : ℕ → Finset (BareSite ι L N K)) (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (hdet : ∀ c : RowIndex (reducedRows L N K Ω), ∀ hi : (c.1 : ℕ) < K,
      ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      (endpointTwist L N K Ω U₀ B hi z : Matrix n n ℂ).det = 1)
    (hXf : ∀ c : RowIndex (reducedRows L N K Ω), ∀ hi : (c.1 : ℕ) < K,
      c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 →
      ‖((expUnit (Complex.I • (B c : Matrix n n ℂ)) *
          referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 *
            endpointTwist L N K Ω U₀ B hi (c.2.1.site + Pi.single c.2.1.dir 1) *
              (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1)⁻¹ :
          (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1)
    (hXi : ∀ c : RowIndex (reducedRows L N K Ω), ∀ hi : (c.1 : ℕ) < K,
      c.2.1.site + Pi.single c.2.1.dir 1 ∈ levelSites L N K Ω c.1 →
      c.2.1.site ∉ levelSites L N K Ω c.1 →
      ‖(((endpointTwist L N K Ω U₀ B hi c.2.1.site)⁻¹ *
          expUnit (Complex.I • (B c : Matrix n n ℂ)) : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) - 1‖ < 1)
    (hB : ‖B‖ < Real.log 2) :
    datumTwist L N K Ω U₀ (inverseDatumTwist L N K Ω U₀ B) = B := by
  rcases isEmpty_or_nonempty n with hn0 | hn0
  · funext c
    exact Subtype.ext (Subsingleton.elim _ _)
  have hlog (Y : tracelessSubmodule n) (hY : ‖(Y : Matrix n n ℂ)‖ < Real.log 2) :
      toTraceless n ((-Complex.I) • seriesLog ℂ ((expUnit (Complex.I • (Y : Matrix n n ℂ)) :
        (Matrix n n ℂ)ˣ) : Matrix n n ℂ)) = Y := by
    have hIY : ‖Complex.I • (Y : Matrix n n ℂ)‖ < Real.log 2 := by
      rwa [norm_smul, Complex.norm_I, one_mul]
    rw [coe_expUnit, seriesLog_exp hIY, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    exact Subtype.ext (by rw [coe_toTraceless, Matrix.tracelessPartCLM_of_trace_eq_zero Y.2])
  have e (a V θ : (Matrix n n ℂ)ˣ) : a * V * θ * V⁻¹ * V * θ⁻¹ * V⁻¹ = a := by group
  funext c
  have hBc : ‖(B c : Matrix n n ℂ)‖ < Real.log 2 := (norm_le_pi_norm B c).trans_lt hB
  by_cases hi : (c.1 : ℕ) < K
  swap
  · unfold datumTwist
    rw [dite_eq_right hi]
    unfold inverseDatumTwist
    rw [dite_eq_right hi]
  by_cases h1 : c.2.1.site + Pi.single c.2.1.dir 1 ∈ levelSites L N K Ω c.1
  · by_cases h2 : c.2.1.site ∈ levelSites L N K Ω c.1
    · unfold datumTwist
      rw [dite_eq_left hi, ite_eq_right (not_not.2 h1), ite_eq_right (not_not.2 h2)]
      exact inverseDatumTwist_apply_of_isInteriorRow L N K Ω U₀ B c ⟨h2, h1⟩
    have h := (inverseDatumTwist_apply_of_initial L N K hn Ω U₀ B c hi h1 h2
      (hdet c hi _ (Or.inl rfl) h2) (hXi c hi h1 h2)).2
    unfold datumTwist
    rw [dite_eq_left hi, ite_eq_right (not_not.2 h1), ite_eq_left h2,
      endpointTwist_inverseDatumTwist, h, mul_inv_cancel_left]
    exact hlog (B c) hBc
  have h := (inverseDatumTwist_apply_of_final L N K hn Ω U₀ B c hi h1
    (hdet c hi _ (Or.inr rfl) h1) (hXf c hi h1)).2
  unfold datumTwist
  rw [dite_eq_left hi, ite_eq_left h1, endpointTwist_inverseDatumTwist, h, e]
  exact hlog (B c) hBc

/-- **Reduction of the involution `(B♮)^♮ = B` on the ball of the bound** (YM3 L30113–30131,
`#n ≤ 3`) to `hζ`, `hdet`, `hV` of `norm_inverseDatumTwist_apply_le_of_det`: on
`(1 + κ) sup |B| ≤ 1/8` the displayed matrices are within `1/7` of `1`
(`norm_seriesLog_expUnit_mul_conj_le`, `norm_seriesLog_exp_mul_exp_le`) and
`sup |B| ≤ 1/8 < log 2` (`datumTwist_inverseDatumTwist`). -/
theorem datumTwist_inverseDatumTwist_of_expUnit (hn : Fintype.card n < 4)
    (Ω : ℕ → Finset (BareSite ι L N K)) (U₀ : LatticeLink (BareSite ι L N K) ι → (Matrix n n ℂ)ˣ)
    (B : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n) {κ : ℝ} (hκ : 0 ≤ κ)
    (hζ : ∀ c : RowIndex (reducedRows L N K Ω), ∀ hi : (c.1 : ℕ) < K,
      ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      ∃ ζ : Matrix n n ℂ, endpointTwist L N K Ω U₀ B hi z = expUnit (Complex.I • ζ) ∧
        ‖ζ‖ ≤ κ * ‖B‖)
    (hdet : ∀ c : RowIndex (reducedRows L N K Ω), ∀ hi : (c.1 : ℕ) < K,
      ∀ z ∈ ({c.2.1.site, c.2.1.site + Pi.single c.2.1.dir 1} :
        Set (ι → ZMod (towerSize L N c.1))), z ∉ levelSites L N K Ω c.1 →
      (endpointTwist L N K Ω U₀ B hi z : Matrix n n ℂ).det = 1)
    (hV : ∀ c : RowIndex (reducedRows L N K Ω), (c.1 : ℕ) < K →
      c.2.1.site + Pi.single c.2.1.dir 1 ∉ levelSites L N K Ω c.1 →
      (referenceAverage L N K U₀ (Nat.le_of_lt_succ c.1.2) c.2.1 : Matrix n n ℂ) ∈
        unitary (Matrix n n ℂ))
    (hB : (1 + κ) * ‖B‖ ≤ 1 / 8) :
    datumTwist L N K Ω U₀ (inverseDatumTwist L N K Ω U₀ B) = B := by
  let +nondep : NormedAlgebra ℚ (Matrix n n ℂ) := .restrictScalars ℚ ℂ (Matrix n n ℂ)
  have hB0 : 0 ≤ ‖B‖ := norm_nonneg B
  have hκB := mul_nonneg hκ hB0
  have hlog : ‖B‖ < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  refine datumTwist_inverseDatumTwist L N K hn Ω U₀ B hdet (fun c hi h1 ↦ ?_)
    (fun c hi h1 h2 ↦ ?_) hlog
  · obtain ⟨ζ, hθ, hζB⟩ := hζ c hi _ (Or.inr rfl) h1
    have hBc : ‖(B c : Matrix n n ℂ)‖ ≤ ‖B‖ := norm_le_pi_norm B c
    have hk := norm_seriesLog_expUnit_mul_conj_le (Y := (B c : Matrix n n ℂ)) (ζ := ζ)
      (hV c hi h1) (by linarith)
    rw [hθ]
    exact hk.1
  · obtain ⟨ζ, hθ, hζB⟩ := hζ c hi _ (Or.inl rfl) h2
    have hBc : ‖(B c : Matrix n n ℂ)‖ ≤ ‖B‖ := norm_le_pi_norm B c
    have hs : ‖-(Complex.I • ζ)‖ + ‖Complex.I • (B c : Matrix n n ℂ)‖ ≤ 1 / 8 := by
      rw [norm_neg, norm_smul, norm_smul, Complex.norm_I, one_mul, one_mul]
      linarith
    rw [hθ, Units.val_mul, coe_expUnit_inv, coe_expUnit]
    exact (norm_seriesLog_exp_mul_exp_le hs).1.trans_lt (by norm_num)

end SeamTwist

end LatticeGauge.LargeField
