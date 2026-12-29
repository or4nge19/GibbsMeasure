/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedConstraintC
public import GibbsMeasure.Mathlib.MeasureTheory.Measure.Haar.Unitary

/-!
# The corrected datum determines the data

T. Bałaban, CMP 99 (1985), 75 (CMP 99a; `reference_docs/10.1007@BF01466594`), Sect. B, (1.30)–(1.32)
and Sect. G (the inverse theorem): the corrected datum `B` of (1.31) (`correctedDatum`) is a
function of the data `V` on the retained bonds, level by level from the finest: on a bond of level
`i` it reads `V` on that bond and, through the normaliser at an end point outside `Λ_{K-i}`
(`retainedNormaliser`), the data of the next finer level `i + 1` only. Bałaban states the
inclusion (1.32) (B.md:163), "`Σ_k ⊂` {configurations with `Q(U₀, η A) = B`}", and calls the
mapping of Theorem 2 "a kind of isomorphism" (G.md:45, after (1.145)); the converse direction — a
configuration of `Σ_k` with the chart `B` has the data `V` — needs that `V ↦ B` is injective.

* `exists_eq_of_correctedDatum_eq`: **the corrected datum is injective on the data** where every
  argument of its logarithm lies in a ball about `1` on which `exp ∘ log = id` (a radius
  depending on `A` only): `B(V) = B(V′)` gives `V = V′`, by downward induction on the level (the
  normaliser of level `i` reads the data of level `i + 1` only; on the finest level it reads the
  background alone).
* `exists_eq_of_towerNewCoordC_eq`: **on `Σ_k` the source chart determines the data**: if the
  charts `Q_{K-i}(U₀, Z)` and `Q_{K-i}(U₀, Z′)` (`towerNewCoordC`) are the corrected data of `V` and
  of `V′` on every retained bond (CMP 99a (1.30) ⇒ (1.31); reduced to the branch of the logarithm
  in `exists_towerNewCoordC_eq_correctedDatum`, `CorrectedDatumIdentification`) and agree, then
  `V = V′`. This is the data clause of the chart of CMP 102b §F (F.md:93: "we get an open set of
  configurations `A′` satisfying (152) … and the above equalities"): with the forward
  identification at both configurations, a configuration of `Σ_k` whose relative field has the
  chart of the critical configuration has the data `V″` of the critical configuration. The
  forward identification needs the axial gauge on every chosen contour; at the carrier's
  `contourFamily` (the family of Proposition 3, `exists_linearizingChange_towerFlatVariationalH`)
  that forces the averaged fields to agree with the background around the loops of two contours
  of one offset, so its use with Proposition 3 needs the averaged axial gauge (CMP 109 (0.11)),
  owed (Divergences CMP102b-P4-C4).
The proved (NC) route with local branches is `LargeField.MixedDataNormaliser`.

* Witness `exists_ne_levelFieldN_correctedDatum_branch`: one level (`K = 0`), `A = ℂ`, the flat
  background, data `V ≠ Ū(1)` with every argument within any prescribed radius of `1`.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N K : ℕ} [NeZero L]
  [NeZero N]

/-- **The data of the next finer level determine the normaliser**: if `V` and `V′` agree on the
retained bonds of the level `i + 1` (or `i + 1 > K`), the fields of the data of that level agree,
and so do the normalisers of the level `i`. -/
theorem retainedNormaliser_congr (F : (ι → ℤ) → Finset (List (ι × Bool)))
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    {V V' : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A} (i : ℕ)
    (h : ∀ (hi : i + 1 < K + 1), V ⟨i + 1, hi⟩ = V' ⟨i + 1, hi⟩) :
    retainedNormaliser F U Ω V i = retainedNormaliser F U Ω V' i := by
  have hD : retainedDataField U Ω V (i + 1) = retainedDataField U Ω V' (i + 1) := by
    funext b
    unfold retainedDataField
    split_ifs with hi hb
    · rw [h hi]
    · rfl
    · rfl
  funext y
  simp only [retainedNormaliser, hD]

variable (A) in
/-- **The corrected datum is injective on the data** (CMP 99a (1.31); the converse of the
inclusion (1.32), Sect. G "a kind of isomorphism"): there is `ρ > 0`, depending on `A` only, such
that for every contour choice `F`, background `U`, domain sequence `Ω` and data `V`, `V′` on the
retained bonds whose arguments of the logarithm in (1.31) all lie within `ρ` of `1`, equal
corrected data `B(V) = B(V′)` give `V = V′`. -/
theorem exists_eq_of_correctedDatum_eq :
    ∃ ρ > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool)))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (V V' : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A),
      (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        ‖(expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U Ω V i b.1.site)) : A) * (V i b : A) *
        (expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U Ω V i (b.1.target (Pi.single · 1))) : A) *
        (((levelFieldN A L N K U i b.1)⁻¹ : unitary A) : A) - 1‖ < ρ) →
      (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        ‖(expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U Ω V' i b.1.site)) : A) * (V' i b : A) *
        (expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U Ω V' i (b.1.target (Pi.single · 1))) : A) *
        (((levelFieldN A L N K U i b.1)⁻¹ : unitary A) : A) - 1‖ < ρ) →
      correctedDatum F U Ω V = correctedDatum F U Ω V' → V = V' := by
  obtain ⟨ρ, hρ, -, hexp⟩ := exists_ball_localLog A
  refine ⟨ρ, hρ, fun F U Ω V V' hV hV' heq ↦ ?_⟩
  have key : ∀ m : ℕ, ∀ i : Fin (K + 1), (i : ℕ) + m = K → V i = V' i := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      have hn := retainedNormaliser_congr F U Ω (V := V) (V' := V') i fun hi' ↦
        ih (m - 1) (by omega) ⟨(i : ℕ) + 1, hi'⟩ (by change (i : ℕ) + 1 + (m - 1) = K; omega)
      funext b
      have h1 := congrFun (congrFun heq i) b
      simp only [correctedDatum, hn] at h1
      have h2 := smul_right_injective A I_ne_zero (neg_injective h1)
      have h3 := ((hexp _ (by simpa only [hn] using hV i b)).1.symm.trans
        (congrArg NormedSpace.exp h2)).trans ((hexp _ (hV' i b)).1)
      set a : A := (expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
        retainedNormaliser F U Ω V' i b.1.site)) : A)
      set c : A := (expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
        retainedNormaliser F U Ω V' i (b.1.target (Pi.single · 1))) : A)
      set w : unitary A := levelFieldN A L N K U i b.1
      have hwr : ((w⁻¹ : unitary A) : A) * (w : A) = 1 := by
        rw [← Submonoid.coe_mul, inv_mul_cancel, OneMemClass.coe_one]
      have h4 : a * (V i b : A) * c = a * (V' i b : A) * c := by
        have := congrArg (· * (w : A)) h3
        simpa only [mul_assoc, hwr, mul_one] using this
      have hau : IsUnit a := Units.isUnit _
      have hcu : IsUnit c := Units.isUnit _
      have h5 : (V i b : A) = (V' i b : A) :=
        hau.mul_left_cancel (hcu.mul_right_cancel h4)
      exact Subtype.ext h5
  funext i
  exact key (K - i) i (by have := i.2; omega)

/-- **On `Σ_k` the source chart determines the data** (CMP 99a (1.30)–(1.32), Sect. G; the data
clause of the chart of CMP 102b §F, F.md:87–93): with `ρ` of `exists_eq_of_correctedDatum_eq`, if
the charts `Q_{K-i}(U₀, Z)`, `Q_{K-i}(U₀, Z′)` are the corrected data of `V`, `V′` on every
retained bond (the conclusion of `exists_towerNewCoordC_eq_correctedDatum`), the arguments of
(1.31) lie within `ρ` of `1`, and the charts agree on the retained bonds, then `V = V′`. -/
theorem exists_eq_of_towerNewCoordC_eq :
    ∃ ρ > 0, ∀ (F : (ι → ℤ) → Finset (List (ι × Bool)))
      (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
      (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
      (V V' : (i : Fin (K + 1)) → ↥(retainedBonds L N K Ω i) → unitary A)
      (Z Z' : LatticeLink (ι → ZMod (towerSize L N K)) ι → A),
      (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        towerNewCoordC F U i Z b.1 = correctedDatum F U Ω V i b) →
      (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        towerNewCoordC F U i Z' b.1 = correctedDatum F U Ω V' i b) →
      (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        ‖(expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U Ω V i b.1.site)) : A) * (V i b : A) *
        (expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U Ω V i (b.1.target (Pi.single · 1))) : A) *
        (((levelFieldN A L N K U i b.1)⁻¹ : unitary A) : A) - 1‖ < ρ) →
      (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        ‖(expUnit (-(if b.1.site ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U Ω V' i b.1.site)) : A) * (V' i b : A) *
        (expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N K Ω i then 0 else
          retainedNormaliser F U Ω V' i (b.1.target (Pi.single · 1))) : A) *
        (((levelFieldN A L N K U i b.1)⁻¹ : unitary A) : A) - 1‖ < ρ) →
      (∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
        towerNewCoordC F U i Z b.1 = towerNewCoordC F U i Z' b.1) → V = V' := by
  obtain ⟨ρ, hρ, H⟩ := exists_eq_of_correctedDatum_eq (ι := ι) (L := L) (N := N) (K := K) A
  refine ⟨ρ, hρ, fun F U Ω V V' Z Z' hZ hZ' hV hV' hQ ↦ H F U Ω V V' hV hV' ?_⟩
  funext i b
  rw [← hZ, ← hZ', hQ]

/-- **Witness of the hypotheses of `exists_eq_of_correctedDatum_eq`**: on one level (`K = 0`),
with `A = ℂ`, the flat background `U = 1` and the whole torus, for every radius `ρ > 0` there are
data `V = e^{i t}` on every retained bond (every link of the torus) which are not the background
averages `Ū(1) = 1` and whose arguments of the logarithm in (1.31) — `V_b` itself, the normaliser
of the finest level reading the background only — lie within `ρ` of `1`. -/
theorem exists_ne_levelFieldN_correctedDatum_branch [Nonempty ι]
    (F : (ι → ℤ) → Finset (List (ι × Bool))) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ V : (i : Fin (0 + 1)) →
        ↥(retainedBonds L N 0 (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N 0)))) i) →
        unitary ℂ,
      (∀ (i : Fin (0 + 1)) (b : ↥(retainedBonds L N 0
          (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N 0)))) i)),
        ‖(expUnit (-(if b.1.site ∈ levelSites L N 0 (fun _ ↦ Finset.univ) i then 0 else
          retainedNormaliser F 1 (fun _ ↦ Finset.univ) V i b.1.site)) : ℂ) * (V i b : ℂ) *
        (expUnit (if b.1.target (Pi.single · 1) ∈ levelSites L N 0 (fun _ ↦ Finset.univ) i
          then 0 else
          retainedNormaliser F 1 (fun _ ↦ Finset.univ) V i (b.1.target (Pi.single · 1))) : ℂ) *
        (((levelFieldN ℂ L N 0 1 i b.1)⁻¹ : unitary ℂ) : ℂ) - 1‖ < ρ) ∧
      ∃ i b, V i b ≠ levelFieldN ℂ L N 0 1 i b.1 := by
  set t : ℝ := min (ρ / 2) 1 with ht
  have ht0 : 0 < t := lt_min (by positivity) one_pos
  have htρ : t < ρ := (min_le_left _ _).trans_lt (by linarith)
  have ht1 : t ≤ 1 := min_le_right _ _
  set w : unitary ℂ := selfAdjoint.expUnitary (t • (1 : selfAdjoint ℂ)) with hw
  have hnorm : ‖(t • (1 : selfAdjoint ℂ) : selfAdjoint ℂ)‖ = t := by
    simp [AddSubgroup.coe_norm, abs_of_pos ht0]
  have hwn : ‖(w : ℂ) - 1‖ < ρ :=
    ((Unitary.norm_expUnitary_sub_one_le _).trans_eq hnorm).trans_lt htρ
  have hwim : (w : ℂ).im = Real.sin t := by
    simp [hw, selfAdjoint.expUnitary_coe, ← Complex.exp_eq_exp_ℂ, Complex.exp_im]
  have hwne : w ≠ 1 := by
    intro h
    have h0 : (w : ℂ).im = 0 := by rw [h]; simp
    exact (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_gt_three])).ne'
      (hwim.symm.trans h0)
  have hlev : ∀ i : Fin (0 + 1), levelFieldN ℂ L N 0
      (1 : LatticeLink (ι → ZMod (towerSize L N 0)) ι → unitary ℂ) i = 1 := by
    intro i
    rw [show (i : ℕ) = 0 by have := i.2; omega]
    exact levelFieldN_self (A := ℂ) (L := L) (N := N) (K := 0) 1
  refine ⟨fun _ _ ↦ w, fun i b ↦ ?_, ?_⟩
  · have hn : ∀ y, retainedNormaliser F (1 : LatticeLink (ι → ZMod (towerSize L N 0)) ι →
        unitary ℂ) (fun _ ↦ Finset.univ) (fun _ _ ↦ w) i y = 0 := by
      intro y
      have hD : retainedDataField (1 : LatticeLink (ι → ZMod (towerSize L N 0)) ι → unitary ℂ)
          (fun _ ↦ Finset.univ) (fun _ _ ↦ w) ((i : ℕ) + 1) =
          levelFieldN ℂ L N 0 1 ((i : ℕ) + 1) := by
        funext b
        unfold retainedDataField
        split_ifs with h hb
        · exact absurd h (by have := i.2; omega)
        · rfl
        · rfl
      rw [retainedNormaliser, hD]
      exact relativeLogAverageUnits_self _ _ _ _ _
    simp only [hn, ite_self, neg_zero, expUnit_zero, Units.val_one, one_mul, mul_one, hlev,
      Pi.one_apply, inv_one, OneMemClass.coe_one]
    exact hwn
  · obtain ⟨μ⟩ := ‹Nonempty ι›
    have hb : (⟨0, μ⟩ : LatticeLink (ι → ZMod (towerSize L N 0)) ι) ∈
        retainedBonds L N 0 (fun _ ↦ (Finset.univ : Finset (ι → ZMod (towerSize L N 0))))
          (0 : Fin (0 + 1)) := by
      rw [retainedBonds_univ]
      simp only [Fin.val_zero, ite_true]
      exact Finset.mem_univ _
    refine ⟨0, ⟨_, hb⟩, ?_⟩
    rw [hlev]
    exact hwne

end LatticeGauge
