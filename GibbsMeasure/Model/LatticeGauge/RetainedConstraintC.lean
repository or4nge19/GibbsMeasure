/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.NewAverageComplexUniform
public import GibbsMeasure.Model.LatticeGauge.DomainSequence

/-!
# The all-level retained-row source constraint on the uniform chart

T. Bałaban, CMP 102 (1985), 255, (20)–(21), (42); CMP 99 (1985), 75, (1.30)–(1.32): the
variational problem is posed on the fields `A` with `R(U₀) D_{U₀}^{η*} A = 0` (the Landau rows)
and `Q_j(U₀, ηA) = B` on the retained bonds `Λ_j` of every level `j` (the source constraint),
`B` the corrected datum (1.31). This file states that constraint on the continued source chart of
`NewAverageComplexUniform`, with the radius and the bounds of that chart (uniform in the volume,
the depth, the background of the curl-aware ball and the contours).

* `structureNewCoordC`: the constraint family of the new averages at a background `U`: on the
  bonds `R j` of every level `j ≤ K`, `Q_{K-j}(U, Z) = towerNewCoordC F U j Z`. The source rows are
  `R = retainedBonds L N K Ω` (CMP 99a (1.12)–(1.13), `Λ_{K-j}` on the level `j`).
* `exists_structureNewCoordC_curlBall`: the normalised family
  `Φ(Z)_j = (L^{K-j} η)⁻¹ Q_{K-j}(U, Z)` on all the levels at once is holomorphic on the ball of
  radius `r`, vanishes at `0` and is bounded by `M` there, `r`, `M` those of
  `exists_towerNewCoordC_curlBall`.
* `exists_linearizingChange_structureNewCoordC_curlBall` (rs103 (2.3)–(2.5), CMP 102b (47)–(56)):
  the linearising change of `exists_linearizingChange_of_fderiv` for all the levels at once; for
  every row datum `b` with `η′ ‖b‖ < s` the field `h b - h D(h b)` solves `Φ = b`; every linear
  row map annihilating the range of `h` (the Landau rows, where `h` is the source minimiser `H`
  with `R D* H = 0`) is unchanged by the change.
* `correctedDatum` (CMP 99a (1.31)): for data `V` on the retained bonds,
  `B_b = -i log (n(b₋)⁻¹ V_b n(b₊) Ū^{K-j}(U)_b⁻¹)`, `n` the exponential of the relative
  logarithmic average (`relativeLogAverageUnits`) of the data of the next finer level, present at
  an end point outside `Λ_{K-j}` only (the factor at `b₊` transported by `R(Ū_b)`, as in the new
  average). Witnesses: the printed interior and entering-bond formulas
  (`correctedDatum_of_mem_levelSites`, `correctedDatum_of_entering`), the reversed entering bond
  (`correctedDatum_of_leaving`), and `B = 0` at the data of the background
  (`correctedDatum_levelFieldN`).
* `exists_solution_correctedDatum_curlBall`: the source constraint (1.32) with the corrected datum
  is solved on the uniform chart, by a field of norm at most `2 η′ ‖b‖`.

NOT the source statement of CMP 102b (42): the backgrounds are those of
`exists_towerNewCoordC_curlBall` (the curl-aware ball, Divergences CMP102b-P4-C4 (vi)); the right
inverse `h` and its bound `η′` are inputs (the source minimiser `H`, `q H = I`, `R D* H = 0`,
rs103 §9 (2), is owed), and the Landau rows enter only through `𝓛 ∘ h = 0`; the identification of
the constraint of a configuration with mixed data `V` in the gauge `(R₀u)‾^j = 1` with
`structureNewCoordC = correctedDatum` (CMP 99a (1.30) ⇒ (1.31)) is reduced to the branch of the
logarithm in `exists_towerNewCoordC_eq_correctedDatum` (`CorrectedDatumIdentification`); the branch
hypotheses on the source class are owed (Divergences CMP102b-P4-C4). CAVEAT (review RV81 F4): that
reduction holds for single-contour choices only (at `contourFamily` its axial hypothesis forces the
averaged fields to coincide on every link inside the blocks, not a gauge condition; the route at
`contourFamily` is `NewAverageTransfer`), and the root average is CMP 109 (0.4), not CMP 99a's
(42).
-/

@[expose] public section

open Complex Metric NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ}

/-! ### The constraint family of the new averages -/

section Rows

variable {N K : ℕ}

/-- **The constraint family of the new averages at a background** (CMP 102b (20), (42);
CMP 99a (1.32)): for bonds `R j` on every level `j ≤ K`, a complex field `Z` of the finest torus
is mapped to the continued source chart `Q_{K-j}(U, Z)` (`towerNewCoordC`) on those bonds. The
source rows are the retained bonds, `R = retainedBonds L N K Ω`. -/
noncomputable def structureNewCoordC (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) : (j : Fin (K + 1)) → R j → A :=
  fun j b ↦ towerNewCoordC F U j Z b

/-- **The normalised constraint family**: the rows of level `j` of `structureNewCoordC` scaled by
`(L^{K-j} η)⁻¹`, the inverse of the spacing of that level (rs103 (1.1)). -/
noncomputable def scaledStructureNewCoordC (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι)) (η : ℝ)
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) : (j : Fin (K + 1)) → R j → A :=
  fun j b ↦ ((((L : ℝ) ^ (K - (j : ℕ)) * η)⁻¹ : ℝ) : ℂ) • structureNewCoordC F U R Z j b

end Rows

/-! ### The corrected datum -/

section Datum

variable {N K : ℕ} [NeZero L] [NeZero N]

/-- **The data as a field of level `i`**: the datum `V` on the retained bonds of the level `i ≤ K`,
the background average `Ū^{K-i}(U)` (`levelFieldN`) on the other bonds and above the finest
level. -/
noncomputable def retainedDataField (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A) (i : ℕ) :
    LatticeLink (ι → ZMod (towerSize L N i)) ι → unitary A := fun b ↦
  if h : i < K + 1 then
    if hb : b ∈ retainedBonds L N K Ω ⟨i, h⟩ then V ⟨i, h⟩ ⟨b, hb⟩ else levelFieldN A L N K U i b
  else levelFieldN A L N K U i b

/-- **The normaliser of the corrected datum at a site `y` of level `i`** (CMP 99a (1.31), CMP 98
(105)): the contour average over the block of `y` of `log (V(Γ) Ū^{K-i-1}(U)(Γ)⁻¹)`, the relative
contour variables of the data of the next finer level `i + 1` (`relativeLogAverageUnits`; Bałaban's
`log (R̄^{j-1}_{0,b₋} V′)(Γ_{b₋,x})`, `V′ = V Ū⁻¹`). It vanishes at the finest level, which has no
finer data. -/
noncomputable def retainedNormaliser (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A) (i : ℕ)
    (y : ι → ZMod (towerSize L N i)) : A :=
  relativeLogAverageUnits (Pi.single · 1) F L (Unitary.toUnits ∘ levelFieldN A L N K U (i + 1))
    (Unitary.toUnits ∘ retainedDataField U Ω V (i + 1)) (torusBlockCenter L (towerSize L N i) y)

/-- **The corrected datum** (T. Bałaban, CMP 99 (1985), 75, (1.31); CMP 102 (1985), 255, (20)):
on a retained bond `b` of level `i` (a bond of `Λ_{K-i}`), with `V′_b = V_b Ū^{K-i}(U)_b⁻¹` and
the normaliser `n` (`retainedNormaliser`) at an end point outside `Λ_{K-i}` (`levelSites`),
`B_b = -i log (e^{-n(b₋)} V_b e^{n(b₊)} Ū^{K-i}(U)_b⁻¹)`
`= -i log (e^{-n(b₋)} V′_b R(Ū^{K-i}(U)_b) e^{n(b₊)})`; the factor at an end point in `Λ_{K-i}` is
`1`. The factor at `b₊` is transported by `R(Ū_b)`, as the normaliser at `c₊` in the new average
(CMP 98 (63), (89); rs103 (2.7)). The printed formula has the entering case `b₋ ∈ Λ_{j-1}`,
`b₊ ∈ Λ_j` (`correctedDatum_of_entering`) and the interior case
(`correctedDatum_of_mem_levelSites`); a leaving bond is the reversed entering bond with the
transport convention of the relative variables (rs103 (2.9), `correctedDatum_of_leaving`). The
identification with the constraint of a configuration with mixed data, CMP 99a (1.30) ⇒ (1.31),
is reduced to the branch of the logarithm in `exists_towerNewCoordC_eq_correctedDatum`
(`CorrectedDatumIdentification`); the branch hypotheses are owed (Divergences CMP102b-P4-C4).
The proved (NC) route with local branches is `LargeField.MixedDataNormaliser`.
CAVEAT (review RV81 F4): for single-contour choices only (at `contourFamily` the axial hypothesis
forces the averaged fields to coincide inside the blocks; the route at `contourFamily` is
`NewAverageTransfer`); the root average is CMP 109 (0.4), not CMP 99a's (42). -/
noncomputable def correctedDatum (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A) (i : Fin (K + 1))
    (b : ↥(retainedBonds L N K Ω i)) : A :=
  -(I • localLog ℂ A
    ((expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
        retainedNormaliser F U Ω V i b.1.site)) : A) * (V i b : A) *
      (expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
        retainedNormaliser F U Ω V i (b.1.target (Pi.single · 1))) : A) *
      (((levelFieldN A L N K U i b.1)⁻¹ : unitary A) : A)))

/-- **The interior case of (1.31)**: for a bond with both end points in `Λ_{K-i}`,
`B_b = -i log V′_b`. -/
theorem correctedDatum_of_mem_levelSites (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A) {i : Fin (K + 1)}
    {b : ↥(retainedBonds L N K Ω i)} (h₁ : b.1.site ∈ levelSites L N K Ω i)
    (h₂ : b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i) :
    correctedDatum F U Ω V i b =
      -(I • localLog ℂ A ((V i b : A) * (((levelFieldN A L N K U i b.1)⁻¹ : unitary A) : A))) := by
  simp only [correctedDatum, h₁, h₂, ↓reduceIte, neg_zero, expUnit_zero, Units.val_one, one_mul,
    mul_one]

/-- **The entering case of (1.31)**: for a bond with `b₋` outside `Λ_{K-i}` and `b₊` in it,
`B_b = -i log (e^{-n(b₋)} V′_b)`. -/
theorem correctedDatum_of_entering (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A) {i : Fin (K + 1)}
    {b : ↥(retainedBonds L N K Ω i)} (h₁ : b.1.site ∉ levelSites L N K Ω i)
    (h₂ : b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i) :
    correctedDatum F U Ω V i b =
      -(I • localLog ℂ A (NormedSpace.exp (-retainedNormaliser F U Ω V i b.1.site) *
        ((V i b : A) * (((levelFieldN A L N K U i b.1)⁻¹ : unitary A) : A)))) := by
  simp only [correctedDatum, h₁, h₂, ↓reduceIte, expUnit_zero, Units.val_one, mul_one,
    coe_expUnit, mul_assoc]

/-- **The leaving case**: for a bond with `b₋` in `Λ_{K-i}` and `b₊` outside it,
`B_b = -i log (V_b e^{n(b₊)} Ū_b⁻¹) = -i log (V′_b R(Ū_b) e^{n(b₊)})`, the reversed entering bond
with the transport convention `U′(x′, x) = R(U₀(x, x′)⁻¹) U′(x, x′)⁻¹` of the relative variables
(CMP 99a (1.17); rs103 (2.9)). -/
theorem correctedDatum_of_leaving (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A) {i : Fin (K + 1)}
    {b : ↥(retainedBonds L N K Ω i)} (h₁ : b.1.site ∈ levelSites L N K Ω i)
    (h₂ : b.1.target (Pi.single · 1) ∉ levelSites L N K Ω i) :
    correctedDatum F U Ω V i b =
      -(I • localLog ℂ A (((V i b : A) * (((levelFieldN A L N K U i b.1)⁻¹ : unitary A) : A)) *
        ((levelFieldN A L N K U i b.1 : A) *
          NormedSpace.exp (retainedNormaliser F U Ω V i (b.1.target (Pi.single · 1))) *
          (((levelFieldN A L N K U i b.1)⁻¹ : unitary A) : A)))) := by
  have h0 : (((levelFieldN A L N K U i b.1)⁻¹ : unitary A) : A) *
      (levelFieldN A L N K U i b.1 : A) = 1 := by
    rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
  have e : (V i b : A) * (((levelFieldN A L N K U i b.1)⁻¹ : unitary A) : A) *
      ((levelFieldN A L N K U i b.1 : A) *
        NormedSpace.exp (retainedNormaliser F U Ω V i (b.1.target (Pi.single · 1))) *
        (((levelFieldN A L N K U i b.1)⁻¹ : unitary A) : A)) =
      (V i b : A) * NormedSpace.exp (retainedNormaliser F U Ω V i (b.1.target (Pi.single · 1))) *
        (((levelFieldN A L N K U i b.1)⁻¹ : unitary A) : A) := by
    simp only [← mul_assoc]
    rw [mul_assoc (V i b : A), h0, mul_one]
  rw [e]
  simp only [correctedDatum, h₁, h₂, ↓reduceIte, neg_zero, expUnit_zero, Units.val_one, one_mul,
    coe_expUnit]

/-- **Witness: the datum of the background vanishes**: if the data are the background averages,
`V_b = Ū^{K-i}(U)_b`, then `B = 0`. -/
theorem correctedDatum_levelFieldN (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    {V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A}
    (hV : ∀ i b, V i b = levelFieldN A L N K U i b.1) : correctedDatum F U Ω V = 0 := by
  have hD : ∀ i, retainedDataField U Ω V i = levelFieldN A L N K U i := fun i ↦ by
    funext b
    unfold retainedDataField
    split_ifs with h hb
    · exact hV _ _
    · rfl
    · rfl
  have hn : ∀ i y, retainedNormaliser F U Ω V i y = 0 := fun i y ↦ by
    rw [retainedNormaliser, hD]
    exact relativeLogAverageUnits_self _ _ _ _ _
  funext i b
  have hu : (V i b : A) * (((levelFieldN A L N K U i b.1)⁻¹ : unitary A) : A) = 1 := by
    rw [hV i b]
    exact Unitary.coe_mul_star_self _
  simp only [correctedDatum, hn, ite_self, neg_zero, expUnit_zero, Units.val_one, mul_one,
    one_mul, hu, (localLog_spec ℂ A).2.1, smul_zero, Pi.zero_apply]

end Datum

/-- **The linearising change moves a point by at most its norm**: if `‖D B‖ ≤ 2 K ‖B‖²` on the
ball of radius `s ≤ 1 / (4 K η + 1)` and `‖h‖ ≤ η`, then `‖B - h D(B)‖ ≤ 2 ‖B‖` there. -/
theorem norm_sub_linearizingChange_le {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] (h : Y →L[ℂ] E) (D : E → Y) {K η s : ℝ}
    (hK : 0 ≤ K) (hη : ‖h‖ ≤ η) (hs : s ≤ 1 / (4 * K * η + 1))
    (hD : ∀ B ∈ ball (0 : E) s, ‖D B‖ ≤ 2 * K * ‖B‖ ^ 2) {B : E} (hB : B ∈ ball 0 s) :
    ‖B - h (D B)‖ ≤ 2 * ‖B‖ := by
  have hη0 : 0 ≤ η := (norm_nonneg h).trans hη
  have hBs : ‖B‖ < s := mem_ball_zero_iff.1 hB
  have hB1 : (4 * K * η + 1) * ‖B‖ ≤ 1 := by
    have h₁ : 0 < 4 * K * η + 1 := by positivity
    rw [le_div_iff₀ h₁] at hs
    nlinarith [norm_nonneg B]
  have hhD : ‖h (D B)‖ ≤ η * (2 * K * ‖B‖ ^ 2) :=
    (h.le_opNorm _).trans (mul_le_mul hη (hD B hB) (norm_nonneg _) hη0)
  have hsm : η * (2 * K * ‖B‖ ^ 2) ≤ ‖B‖ := by
    have : 0 ≤ K * η * ‖B‖ := by positivity
    nlinarith [norm_nonneg B]
  calc ‖B - h (D B)‖ ≤ ‖B‖ + ‖h (D B)‖ := norm_sub_le _ _
    _ ≤ 2 * ‖B‖ := by linarith

/-! ### The constraint on the uniform chart -/

section Uniform

variable [NeZero L]

variable (A L) in
/-- **The constraint family on every level, on the uniform ball** (rs103 §9 (1), CMP 102b (42)):
with `r`, `M` of `exists_towerNewCoordC_curlBall` (depending on `d`, `L ≥ 2` and `A` only), for
every choice of contours, volume, depth and spacing with `L^K η ≤ 1`, Hermitian background `Z₀`
of the curl-aware ball of radius `r` and bonds `R j` on every level: the normalised family
`scaledStructureNewCoordC` (all the levels at once) is holomorphic on the ball of radius `r`,
vanishes at `0` and is bounded by `M` there.

NOT the source statement: the backgrounds of `exists_towerNewCoordC_curlBall` (Divergences
CMP102b-P4-C4 (vi)). -/
theorem exists_structureNewCoordC_curlBall [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ M ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K : ℕ) [NeZero N] (η : ℝ) (hη : 0 < η),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Z₀ : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))
        (hZ₀ : fieldStar (ScaledSup.toFun Z₀) = ScaledSup.toFun Z₀), ‖Z₀‖ ≤ r →
      ∀ R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι),
        AnalyticOnNhd ℂ (fun Z : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) ↦
          scaledStructureNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) R η
            (ScaledSup.toFun Z)) (ball 0 r) ∧
        scaledStructureNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) R η 0 = 0 ∧
        ∀ Z ∈ ball (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)) r,
          ‖scaledStructureNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) R η
            (ScaledSup.toFun Z)‖ ≤ M := by
  obtain ⟨r, hr, M, hM, H⟩ := exists_towerNewCoordC_curlBall (ι := ι) A L hL
  refine ⟨r, hr, M, hM, fun F hF N K _ η hη hN hσ Z₀ hZ₀ hZ₀r R ↦ ⟨fun Z hZ ↦ ?_, ?_, ?_⟩⟩
  · have hZ' : ‖Z‖ ≤ r := le_of_lt (by simpa using hZ)
    have e : (⇑(ScaledSup.equiv (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)) :
        ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) →
          LatticeLink (ι → ZMod (towerSize L N K)) ι → A) = fun Z' ↦ ScaledSup.toFun Z' :=
      funext fun _ ↦ rfl
    have h₂ := (ScaledSup.equiv (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)).analyticAt Z
    rw [e] at h₂
    unfold scaledStructureNewCoordC structureNewCoordC
    refine AnalyticAt.pi fun j ↦ AnalyticAt.pi fun b ↦ ?_
    have h₁ : AnalyticAt ℂ
        (fun Z' : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) ↦
          towerNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) j (ScaledSup.toFun Z')) Z :=
      (H F hF N K η hη hN hσ Z₀ hZ₀ hZ₀r j j.is_le Z hZ').2.1.comp h₂
    exact (analyticAt_pi_iff.1 h₁ b.1).fun_const_smul
  · funext j b
    have h₀ := (H F hF N K η hη hN hσ Z₀ hZ₀ hZ₀r j j.is_le 0 (by simpa using hr.le)).1
    simp only [scaledStructureNewCoordC, structureNewCoordC, h₀, Pi.zero_apply, smul_zero]
  · intro Z hZ
    have hZ' : ‖Z‖ ≤ r := le_of_lt (by simpa using hZ)
    refine (pi_norm_le_iff_of_nonneg hM).2 fun j ↦ (pi_norm_le_iff_of_nonneg hM).2 fun b ↦ ?_
    have hσ0 : 0 < (L : ℝ) ^ (K - (j : ℕ)) * η :=
      mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hη
    simp only [scaledStructureNewCoordC, structureNewCoordC]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hσ0),
      inv_mul_le_iff₀ hσ0]
    exact (H F hF N K η hη hN hσ Z₀ hZ₀ hZ₀r j j.is_le Z hZ').2.2 b

variable (A L) in
/-- **The linearising change of the constraint on every level, on the uniform ball** (rs103
(2.3)–(2.5); CMP 102b (42), (47)–(56); CMP 99 (1985), 75, (1.113)–(1.117)): with `r`, `M` of
`exists_structureNewCoordC_curlBall`, for bonds `R j` on every level and every right inverse `h`
of the derivative at `0` of the normalised family `Φ = scaledStructureNewCoordC` (all the levels
at once) with `‖h‖ ≤ η′`, there is `D`, holomorphic on the ball of radius
`s = min (r / 8) (1 / (4 (24 M / r²) η′ + 1))`, with
* `Φ(B - h D(B)) = Φ′(0) B` and `‖D(B)‖ ≤ 2 (24 M / r²) ‖B‖²` on that ball;
* for every row datum `b` with `η′ ‖b‖ < s`: `Φ(h b - h D(h b)) = b` (the constraint is solved)
  and `‖h b - h D(h b)‖ ≤ 2 η′ ‖b‖`;
* every linear map `𝓛` with `𝓛 ∘ h = 0` satisfies `𝓛 (B - h D(B)) = 𝓛 B` (CMP 102b: the Landau
  rows `R(U₀) D_{U₀}^{η*}` are kept when `h` is the source minimiser `H`, `R D* H = 0`).
The radius and the bounds do not depend on the volume, the depth, the background, the contours
or the rows.

NOT the source statement: the backgrounds of `exists_towerNewCoordC_curlBall`; `h`, `η′` are
inputs (the source `H`, rs103 §9 (2), is owed); the constants `8`, `24`, `4`, `2` are ours
(`exists_linearizingChange_of_fderiv`, `norm_sub_linearizingChange_le`). -/
theorem exists_linearizingChange_structureNewCoordC_curlBall [FiniteDimensional ℂ A]
    {W : Type*} [AddCommGroup W] [Module ℂ W] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ M ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K : ℕ) [NeZero N] (η : ℝ) (hη : 0 < η),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Z₀ : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))
        (hZ₀ : fieldStar (ScaledSup.toFun Z₀) = ScaledSup.toFun Z₀), ‖Z₀‖ ≤ r →
      ∀ (R : (j : Fin (K + 1)) → Finset (LatticeLink (ι → ZMod (towerSize L N j)) ι))
        (h : ((j : Fin (K + 1)) → R j → A) →L[ℂ]
          ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)) (η' : ℝ),
        (∀ w, fderiv ℂ (fun Z ↦ scaledStructureNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀)
          R η (ScaledSup.toFun Z)) 0 (h w) = w) → ‖h‖ ≤ η' →
        ∃ D : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) →
            (j : Fin (K + 1)) → R j → A,
          AnalyticOnNhd ℂ D (ball 0 (min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1)))) ∧
          (∀ B ∈ ball 0 (min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1))),
            scaledStructureNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) R η
                (ScaledSup.toFun (B - h (D B))) =
              fderiv ℂ (fun Z ↦ scaledStructureNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀)
                R η (ScaledSup.toFun Z)) 0 B ∧
            ‖D B‖ ≤ 2 * (24 * M / r ^ 2) * ‖B‖ ^ 2) ∧
          (∀ b, η' * ‖b‖ < min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1)) →
            scaledStructureNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) R η
              (ScaledSup.toFun (h b - h (D (h b)))) = b ∧
            ‖h b - h (D (h b))‖ ≤ 2 * η' * ‖b‖) ∧
          ∀ 𝓛 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) →ₗ[ℂ] W,
            (∀ w, 𝓛 (h w) = 0) → ∀ B, 𝓛 (B - h (D B)) = 𝓛 B := by
  obtain ⟨r, hr, M, hM, H⟩ := exists_structureNewCoordC_curlBall (ι := ι) A L hL
  refine ⟨r, hr, M, hM, fun F hF N K _ η hη hN hσ Z₀ hZ₀ hZ₀r R h η' hh hη' ↦ ?_⟩
  obtain ⟨han, h0, hbd⟩ := H F hF N K η hη hN hσ Z₀ hZ₀ hZ₀r R
  obtain ⟨D, hDan, hD⟩ := exists_linearizingChange_of_fderiv h hr han hbd
    (by simpa only [ScaledSup.toFun_zero] using h0) hh hη'
  refine ⟨D, hDan, hD, fun b hbs ↦ ?_, fun 𝓛 h𝓛 B ↦ by rw [map_sub, h𝓛, sub_zero]⟩
  have hhb : ‖h b‖ ≤ η' * ‖b‖ :=
    (h.le_opNorm b).trans (mul_le_mul_of_nonneg_right hη' (norm_nonneg b))
  have hx : h b ∈ ball (0 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))
      (min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1))) :=
    mem_ball_zero_iff.2 (hhb.trans_lt hbs)
  refine ⟨(hD (h b) hx).1.trans (hh b), ?_⟩
  have h2 := norm_sub_linearizingChange_le h D (div_nonneg (by linarith) (by positivity)) hη'
    (min_le_right _ _) (fun B hB ↦ (hD B hB).2) hx
  calc ‖h b - h (D (h b))‖ ≤ 2 * ‖h b‖ := h2
    _ ≤ 2 * (η' * ‖b‖) := by gcongr
    _ = 2 * η' * ‖b‖ := by ring

variable (A L) in
/-- **The source constraint with the corrected datum, on the uniform chart** (CMP 102b (20)–(21),
(42); CMP 99a (1.31)–(1.32)): with `r`, `M` of `exists_structureNewCoordC_curlBall`, on the
retained bonds `Λ` of a family of domains `Ω` (`retainedBonds`), for every right inverse `h` of
the derivative at `0` of the normalised retained rows with `‖h‖ ≤ η′` and every datum `V` on the
retained bonds whose normalised corrected datum `b_j = (L^{K-j} η)⁻¹ B_j` (`correctedDatum`)
satisfies `η′ ‖b‖ < s = min (r / 8) (1 / (4 (24 M / r²) η′ + 1))`, there is a field `a` of the
curl-aware space with
* `Q_{K-j}(U, a) = B` on the retained bonds of every level (`structureNewCoordC = correctedDatum`);
* `𝓛 a = 0` for every linear map with `𝓛 ∘ h = 0` (the Landau rows, for `h` the source `H`);
* `‖a‖ ≤ 2 η′ ‖b‖`.

NOT the source statement: as `exists_linearizingChange_structureNewCoordC_curlBall`; moreover the
identification of the constraint of a configuration with mixed data `V` (in the gauge
`(R₀u)‾^j = 1` of CMP 99a (1.29)) with `structureNewCoordC = correctedDatum` (CMP 99a
(1.30) ⇒ (1.31)) is reduced to the branch of the logarithm
(`exists_towerNewCoordC_eq_correctedDatum`), the branch hypotheses owed — for single-contour
choices only (review RV81 F4: at `contourFamily` the axial hypothesis forces the averaged fields to
coincide inside the blocks; the route at `contourFamily` is `NewAverageTransfer`), with the root
average CMP 109 (0.4), not CMP 99a's (42); the bound `|B| < 2 d L α₁` is
`exists_norm_correctedDatum_lt`. -/
theorem exists_solution_correctedDatum_curlBall [FiniteDimensional ℂ A]
    {W : Type*} [AddCommGroup W] [Module ℂ W] (hL : 2 ≤ L) :
    ∃ r > 0, ∃ M ≥ 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool))), IsContourChoice F →
    ∀ (N K : ℕ) [NeZero N] (η : ℝ) (hη : 0 < η),
      2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N → (L : ℝ) ^ K * η ≤ 1 →
      ∀ (Z₀ : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη))
        (hZ₀ : fieldStar (ScaledSup.toFun Z₀) = ScaledSup.toFun Z₀), ‖Z₀‖ ≤ r →
      ∀ (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
        (h : ((j : Fin (K + 1)) → retainedBonds L N K Ω j → A) →L[ℂ]
          ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη)) (η' : ℝ),
        (∀ w, fderiv ℂ (fun Z ↦ scaledStructureNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀)
          (retainedBonds L N K Ω) η (ScaledSup.toFun Z)) 0 (h w) = w) → ‖h‖ ≤ η' →
        ∀ (V : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A)
          (b : (j : Fin (K + 1)) → retainedBonds L N K Ω j → A),
          (∀ j c, b j c = ((((L : ℝ) ^ (K - (j : ℕ)) * η)⁻¹ : ℝ) : ℂ) •
            correctedDatum F (unitaryField (ScaledSup.toFun Z₀) hZ₀) Ω V j c) →
          η' * ‖b‖ < min (r / 8) (1 / (4 * (24 * M / r ^ 2) * η' + 1)) →
          ∃ a : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη),
            structureNewCoordC F (unitaryField (ScaledSup.toFun Z₀) hZ₀) (retainedBonds L N K Ω)
              (ScaledSup.toFun a) = correctedDatum F (unitaryField (ScaledSup.toFun Z₀) hZ₀) Ω V ∧
            (∀ 𝓛 : ScaledSup (torusCurlScaling (ι := ι) A (towerSize L N K) η hη) →ₗ[ℂ] W,
              (∀ w, 𝓛 (h w) = 0) → 𝓛 a = 0) ∧
            ‖a‖ ≤ 2 * η' * ‖b‖ := by
  obtain ⟨r, hr, M, hM, H⟩ :=
    exists_linearizingChange_structureNewCoordC_curlBall (ι := ι) A L (W := W) hL
  refine ⟨r, hr, M, hM, fun F hF N K _ η hη hN hσ Z₀ hZ₀ hZ₀r Ω h η' hh hη' V b hb hbs ↦ ?_⟩
  obtain ⟨D, -, -, hsol, hland⟩ :=
    H F hF N K η hη hN hσ Z₀ hZ₀ hZ₀r (retainedBonds L N K Ω) h η' hh hη'
  obtain ⟨hΦ, hnorm⟩ := hsol b hbs
  refine ⟨h b - h (D (h b)), ?_, fun 𝓛 h𝓛 ↦ by rw [hland 𝓛 h𝓛, h𝓛], hnorm⟩
  funext j c
  have hσ0 : 0 < (L : ℝ) ^ (K - (j : ℕ)) * η :=
    mul_pos (pow_pos (Nat.cast_pos.2 (NeZero.pos L)) _) hη
  have hc : ((((L : ℝ) ^ (K - (j : ℕ)) * η)⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (inv_ne_zero hσ0.ne')
  have e := congrFun (congrFun hΦ j) c
  rw [hb j c] at e
  exact smul_right_injective A hc e

end Uniform

end LatticeGauge
