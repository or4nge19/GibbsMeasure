/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.AxialEstimateTower
public import GibbsMeasure.Model.LatticeGauge.ContourBarycenter
public import GibbsMeasure.Mathlib.Analysis.Normed.Algebra.ExpBarycenter.Diameter
public import GibbsMeasure.Model.LatticeGauge.FaceExtension

/-!
# The axial-gauge estimate with averaged contour variables

T. Bałaban, CMP 109 (1987) 249, §0, (0.5)–(0.11) and (2.2): the axial gauge of the inductive
construction fixes the **averaged** contour variables `M({U(Γ)}_{Γ ∈ G(y, x)}) = 1` (CMP 109 §0:
"a Euclidean invariant definition of the axial gauge fixing … averaging the contour variables
`{U(Γ)}_{Γ∈G(y,x)}`, rather than … one contour variable `U(Γ_{y,x})`"), not the single contour
variables of CMP 99a (1.15). This file proves CMP 99a Lemma 1 in that gauge (research note: the
barycentric Lemma 1 needed by CHART-X).

* `norm_sub_le_of_torusSpecialUnitaryNearRelativeAxial`: the single-contour Lemma 1 when the
  axial contour variables are only within `η` of the background's, through the relative axial
  frames (`relativeAxialFrame`), up to `2 η`.
* `norm_sub_le_of_torusSpecialUnitaryBarycentricAxial`: let `1` be an exponential barycenter
  within `r ≤ 1/4` of the relative contour variables `W(Γ) W₀(Γ)⁻¹`, `Γ ∈ G(y, x)`, at every site
  (the averaged axial gauge of `W` relative to `W₀`), let the plaquettes of `W` and `W₀` be within
  `δ` of `1`, and the averages within `a`. Then every link of `W` is within
  `a + (π + 4) ((d + 1) L)² δ + 16 (d L)² δ` of the link of `W₀`.
* `eventually_norm_sub_one_le_of_specialUnitaryContourBarycenter_eq_one`: the absolute form
  (`W₀ = 1`) in the carrier's barycentric gauge (2.2), `specialUnitaryContourBarycenter = 1` off
  the block centres, for all small tolerances `r`, `ε`, uniformly in the torus. The condition of
  `levelContourVariable`, `IsDomainStepCritical` and `IsDomainAxialMinimiser` reads the mean (0.10)
  in `sl(n, ℂ)` (`specialUnitaryContourLieMean`), which near the diagonal is this barycenter
  (`eventually_specialUnitaryContourBarycenter_eq_lieMean`); the estimate in that form is not
  stated here.

**Proof.** The relative contour variables of one family are within `2 (d L)² δ` of each other
(the Stokes bound `norm_pathHolonomy_sub_le_of_mem_contourFamily`), so each is within
`8 (d L)² δ` of their barycenter `1` (`NormedSpace.IsExpBarycenter.norm_coe_sub_le`): the single
axial contour variable is nearly `1`. The frames `u(x) = W₀(Γ_x)⁻¹ W(Γ_x)` (`Γ_x` the axial contour
from the block centre, `u = 1` at the centres) then gauge `W` exactly into the single-contour axial
gauge relative to `W₀`, without changing its plaquette norms or its block averages; the
single-contour Lemma 1 (`norm_sub_le_of_torusSpecialUnitaryRelativeAxial`) applies, and the
frames move every link by at most `16 (d L)² δ`.
-/

@[expose] public section

open Real

namespace LatticeGauge

variable {ι n : Type*} [Fintype ι] [LinearOrder ι] [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

section OneStep

variable {L N : ℕ} [NeZero L] [NeZero N] {δ : ℝ}

/-- The relative contour variable `W(Γ) W₀(Γ)⁻¹` in `U(n)` from the centre of the block of `x`. -/
noncomputable abbrev relativeContourVariable
    (W₀ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (x : ι → ZMod (L * N)) (Γ : List (ι × Bool)) : unitary (Matrix n n ℂ) :=
  pathHolonomy (Pi.single · 1) (toUnitaryField W)
      (torusBlockCenter L N (torusBlockIndex L N x)) Γ *
    (pathHolonomy (Pi.single · 1) (toUnitaryField W₀)
      (torusBlockCenter L N (torusBlockIndex L N x)) Γ)⁻¹

variable (L N) in
/-- **The relative axial frame** `u(x) = W₀(Γ_x)⁻¹ W(Γ_x)`, `Γ_x` the axial contour (in the order
of `Finset.univ.toList`) from the centre of the block of `x` to `x`. -/
noncomputable def relativeAxialFrame
    (W₀ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (x : ι → ZMod (L * N)) : Matrix.specialUnitaryGroup n ℂ :=
  (pathHolonomy (Pi.single · 1) W₀ (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord (Finset.univ : Finset ι).toList (torusBlockOffset L N x)))⁻¹ *
    pathHolonomy (Pi.single · 1) W (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord (Finset.univ : Finset ι).toList (torusBlockOffset L N x))

theorem relativeAxialFrame_torusBlockCenter
    (W₀ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (z : ι → ZMod N) : relativeAxialFrame L N W₀ W (torusBlockCenter L N z) = 1 := by
  simp [relativeAxialFrame, torusBlockIndex_torusBlockCenter, torusBlockOffset_torusBlockCenter,
    axialWord_zero]

omit [NeZero L] [NeZero N] in
theorem norm_relativeAxialFrame_sub_one
    (W₀ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (x : ι → ZMod (L * N)) :
    ‖((Matrix.specialUnitaryGroup.toUnitary (relativeAxialFrame L N W₀ W x) :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ =
      ‖((pathHolonomy (Pi.single · 1) (toUnitaryField W)
          (torusBlockCenter L N (torusBlockIndex L N x))
          (axialWord (Finset.univ : Finset ι).toList (torusBlockOffset L N x)) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
        pathHolonomy (Pi.single · 1) (toUnitaryField W₀)
          (torusBlockCenter L N (torusBlockIndex L N x))
          (axialWord (Finset.univ : Finset ι).toList (torusBlockOffset L N x))‖ := by
  rw [pathHolonomy_toUnitaryField, pathHolonomy_toUnitaryField,
    ← CStarRing.norm_coe_unitary_inv_mul_sub_one, relativeAxialFrame, map_mul, map_inv]

/-- **The relative axial frame gauges `W` into the single-contour axial gauge of `W₀`.** -/
theorem pathHolonomy_gaugeTransform_relativeAxialFrame
    (W₀ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)
    (x : ι → ZMod (L * N)) :
    pathHolonomy (Pi.single · 1)
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
          (relativeAxialFrame L N W₀ W) W)
        (torusBlockCenter L N (torusBlockIndex L N x))
        (axialWord (Finset.univ : Finset ι).toList (torusBlockOffset L N x)) =
      pathHolonomy (Pi.single · 1) W₀ (torusBlockCenter L N (torusBlockIndex L N x))
        (axialWord (Finset.univ : Finset ι).toList (torusBlockOffset L N x)) := by
  have hend : pathEnd (Pi.single · 1) (torusBlockCenter L N (torusBlockIndex L N x))
      (axialWord (Finset.univ : Finset ι).toList (torusBlockOffset L N x)) = x := by
    rw [pathEnd_axialWord_of_nodup (Finset.nodup_toList _)
      (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)), sum_zsmul_single_one]
    exact torusBlockCenter_torusBlockIndex_add_torusBlockOffset x
  rw [pathHolonomy_gaugeTransform, hend, relativeAxialFrame_torusBlockCenter, one_mul,
    relativeAxialFrame, mul_inv_rev, inv_inv, mul_inv_cancel_left]

/-- **The single-contour Lemma 1 with nearly axial contours**: if the axial contour variables of
`W` are within `η` of those of `W₀` (instead of equal), the conclusion of
`norm_sub_le_of_torusSpecialUnitaryRelativeAxial` holds up to `2 η`. -/
theorem norm_sub_le_of_torusSpecialUnitaryNearRelativeAxial
    {W₀ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ} {η : ℝ}
    (hη : ∀ x, ‖((pathHolonomy (Pi.single · 1) (toUnitaryField W)
          (torusBlockCenter L N (torusBlockIndex L N x))
          (axialWord (Finset.univ : Finset ι).toList (torusBlockOffset L N x)) :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
        pathHolonomy (Pi.single · 1) (toUnitaryField W₀)
          (torusBlockCenter L N (torusBlockIndex L N x))
          (axialWord (Finset.univ : Finset ι).toList (torusBlockOffset L N x))‖ ≤ η)
    (hp₀ : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W₀) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ)
    (hp : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ) (hδ : 0 ≤ δ)
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    {a : ℝ} (hM : ∀ c, ‖((torusSpecialUnitaryBlockAverageMap L N W c :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - torusSpecialUnitaryBlockAverageMap L N W₀ c‖
        ≤ a)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - W₀ l‖ ≤
      a + (π + 4) * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) + 2 * η := by
  have hu (x : ι → ZMod (L * N)) :
      ‖((Matrix.specialUnitaryGroup.toUnitary (relativeAxialFrame L N W₀ W x) :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ η := by
    rw [norm_relativeAxialFrame_sub_one]
    exact hη x
  have hpl : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (relativeAxialFrame L N W₀ W) W)) p : unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤
        δ := by
    intro p
    rw [toUnitaryField_gaugeTransform, plaquetteHolonomy_gaugeTransform]
    have h := CStarRing.norm_coe_unitary_inv_mul_mul_sub_one
      ((Matrix.specialUnitaryGroup.toUnitary ∘ relativeAxialFrame L N W₀ W) p.site)⁻¹
      (plaquetteHolonomy (Pi.single · 1) (toUnitaryField W) p)
    rw [inv_inv] at h
    rw [h]
    exact hp p
  have havg : torusSpecialUnitaryBlockAverageMap L N
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (relativeAxialFrame L N W₀ W) W) = torusSpecialUnitaryBlockAverageMap L N W := by
    rw [torusSpecialUnitaryBlockAverageMap_gaugeTransform]
    have h1 : relativeAxialFrame L N W₀ W ∘ torusBlockCenter L N = 1 :=
      funext fun z ↦ relativeAxialFrame_torusBlockCenter W₀ W z
    rw [h1, gaugeTransform_one]
  have h1 := norm_sub_le_of_torusSpecialUnitaryRelativeAxial (Finset.nodup_toList _)
    (fun μ ↦ Finset.mem_toList.2 (Finset.mem_univ μ)) (W₀ := W₀)
    (fun x ↦ pathHolonomy_gaugeTransform_relativeAxialFrame W₀ W x) hp₀ hpl hδ hRM hn (a := a)
    (fun c ↦ by rw [havg]; exact hM c) l
  have h2 : ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
      ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        (relativeAxialFrame L N W₀ W) W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ)‖ ≤
        2 * η := by
    set u := relativeAxialFrame L N W₀ W with hu_def
    have e : ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u W l :
        Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
        ((Matrix.specialUnitaryGroup.toUnitary (u l.site) *
          Matrix.specialUnitaryGroup.toUnitary (W l) *
          (Matrix.specialUnitaryGroup.toUnitary (u (l.target (Pi.single · 1))))⁻¹ :
            unitary (Matrix n n ℂ)) : Matrix n n ℂ) := by
      simp [gaugeTransform_apply]
      rfl
    have e' : ((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) =
        ((1 * Matrix.specialUnitaryGroup.toUnitary (W l) * 1 : unitary (Matrix n n ℂ)) :
          Matrix n n ℂ) := by simp
    rw [e, e']
    refine (CStarRing.norm_coe_unitary_mul_sub_mul_le _ _ _ _).trans ?_
    have h₃ := CStarRing.norm_coe_unitary_mul_sub_mul_le (1 : unitary (Matrix n n ℂ))
      (Matrix.specialUnitaryGroup.toUnitary (u l.site))
      (Matrix.specialUnitaryGroup.toUnitary (W l)) (Matrix.specialUnitaryGroup.toUnitary (W l))
    rw [sub_self, norm_zero, add_zero] at h₃
    have h₄ : ‖((1 : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
        ((Matrix.specialUnitaryGroup.toUnitary (u (l.target (Pi.single · 1))))⁻¹ :
          unitary (Matrix n n ℂ))‖ ≤ η := by
      rw [OneMemClass.coe_one, norm_sub_rev, CStarRing.norm_coe_unitary_inv_sub_one]
      exact hu _
    have h₅ : ‖((1 : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
        Matrix.specialUnitaryGroup.toUnitary (u l.site)‖ ≤ η := by
      rw [OneMemClass.coe_one, norm_sub_rev]
      exact hu _
    linarith
  calc ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - W₀ l‖
      ≤ ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
          ((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (relativeAxialFrame L N W₀ W) W l : Matrix.specialUnitaryGroup n ℂ) :
              Matrix n n ℂ)‖ +
        ‖((gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
            (relativeAxialFrame L N W₀ W) W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) -
          W₀ l‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 * η + (a + (π + 4) * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ)) :=
        add_le_add h2 h1
    _ = _ := by ring

omit [NeZero N] in
/-- **The relative contour variables of one family are within `2 (d L)² δ` of each other.** -/
theorem norm_relativeContourVariable_sub_le
    {W₀ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hp₀ : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W₀) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ)
    (hp : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ) (hδ : 0 ≤ δ)
    (x : ι → ZMod (L * N)) (Γ₁ Γ₂ : contourFamily (torusBlockOffset L N x)) :
    ‖((relativeContourVariable W₀ W x Γ₁ : unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
      relativeContourVariable W₀ W x Γ₂‖ ≤ 2 * (((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ) := by
  have hoff := torusBlockOffset_mem_blockOffsets (L := L) (N := N) x
  have h₁ := norm_pathHolonomy_sub_le_of_mem_contourFamily (U := toUnitaryField W)
    hp hδ hoff Γ₁.2 Γ₂.2 (torusBlockCenter L N (torusBlockIndex L N x))
  have h₂ := norm_pathHolonomy_sub_le_of_mem_contourFamily (U := toUnitaryField W₀)
    hp₀ hδ hoff Γ₁.2 Γ₂.2 (torusBlockCenter L N (torusBlockIndex L N x))
  refine (CStarRing.norm_coe_unitary_mul_sub_mul_le _ _ _ _).trans ?_
  rw [CStarRing.norm_coe_unitary_inv_sub_inv]
  linarith

/-- **CMP 99a Lemma 1 in the averaged axial gauge** (CMP 109 (0.11), (2.2)): if `1` is an
exponential barycenter within `r ≤ 1/4` of the relative contour variables at every site, the
plaquettes are within `δ` of `1` and the special unitary averages within `a`, then
`‖W l - W₀ l‖ ≤ a + (π + 4) ((d + 1) L)² δ + 16 (d L)² δ`, for `n (2 (d + 1) L)² δ < 2` and a torus
not too small. -/
theorem norm_sub_le_of_torusSpecialUnitaryBarycentricAxial {r : ℝ} (hr : r ≤ 1 / 4)
    {W₀ W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ}
    (hax : ∀ x, NormedSpace.IsExpBarycenter r
      (fun Γ : contourFamily (torusBlockOffset L N x) ↦
        ((relativeContourVariable W₀ W x Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1)
    (hp₀ : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W₀) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ)
    (hp : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W) p :
      unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ) (hδ : 0 ≤ δ)
    (hRM : 2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N)
    (hn : (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2)
    {a : ℝ} (hM : ∀ c, ‖((torusSpecialUnitaryBlockAverageMap L N W c :
      Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - torusSpecialUnitaryBlockAverageMap L N W₀ c‖
        ≤ a)
    (l : LatticeLink (ι → ZMod (L * N)) ι) :
    ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - W₀ l‖ ≤
      a + (π + 4) * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) +
        16 * (((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ) := by
  have hη (x : ι → ZMod (L * N)) : ‖((pathHolonomy (Pi.single · 1) (toUnitaryField W)
        (torusBlockCenter L N (torusBlockIndex L N x))
        (axialWord (Finset.univ : Finset ι).toList (torusBlockOffset L N x)) :
          unitary (Matrix n n ℂ)) : Matrix n n ℂ) -
      pathHolonomy (Pi.single · 1) (toUnitaryField W₀)
        (torusBlockCenter L N (torusBlockIndex L N x))
        (axialWord (Finset.univ : Finset ι).toList (torusBlockOffset L N x))‖ ≤
        8 * (((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ) := by
    have h := NormedSpace.IsExpBarycenter.norm_coe_sub_le (V := 1) hr
      (by simpa using hax x) (norm_relativeContourVariable_sub_le hp₀ hp hδ x)
      ⟨_, axialWord_mem_contourFamily (torusBlockOffset L N x)⟩
    rw [CStarRing.norm_coe_unitary_sub]
    simp only [OneMemClass.coe_one] at h
    linarith
  have h := norm_sub_le_of_torusSpecialUnitaryNearRelativeAxial hη hp₀ hp hδ hRM hn hM l
  linarith

/-! ### The absolute averaged axial gauge of CMP 109 (2.2) -/

open Filter Topology in
/-- **CMP 99a Lemma 1 in the axial gauge of CMP 109 (2.2)**: for all small tolerances `r`, `ε` of
the barycenter, uniformly in the torus, a special unitary field whose averaged contour variables
`specialUnitaryContourBarycenter` are `1` off the block centres, with plaquettes within `δ` of `1`
(`(d L)² δ < ε`) and averages within `a` of `1`, has every link within
`a + (π + 4) ((d + 1) L)² δ + 16 (d L)² δ` of `1`. -/
theorem eventually_norm_sub_one_le_of_specialUnitaryContourBarycenter_eq_one :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ (N : ℕ) [NeZero N]
      (W : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ) (δ a : ℝ),
      0 ≤ δ → ((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ < ε →
      (∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField W) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ) →
      2 * (2 * (Fintype.card ι + 1) * L + 1) ≤ L * N →
      (Fintype.card n : ℝ) * (((2 * (Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) < 2 →
      (∀ x, x ∉ Set.range (torusBlockCenter L N) →
        specialUnitaryContourBarycenter r ε W (torusBlockCenter L N (torusBlockIndex L N x))
          (torusBlockOffset L N x) = 1) →
      (∀ c, ‖((torusSpecialUnitaryBlockAverageMap L N W c : Matrix.specialUnitaryGroup n ℂ) :
        Matrix n n ℂ) - 1‖ ≤ a) →
      ∀ l, ‖((W l : Matrix.specialUnitaryGroup n ℂ) : Matrix n n ℂ) - 1‖ ≤
        a + (π + 4) * ((((Fintype.card ι + 1) * L : ℕ) : ℝ) ^ 2 * δ) +
          16 * (((Fintype.card ι * L : ℕ) : ℝ) ^ 2 * δ) := by
  have hne (q : ι → ℤ) : Nonempty (contourFamily q) := inferInstance
  filter_upwards [eventually_eventually_all_finset (blockOffsets (ι := ι) L) fun q _ ↦
      NormedSpace.eventually_unitaryExpBarycenter (A := Matrix n n ℂ) (ι := contourFamily q),
    eventually_contourBarycenter_mem_range_toUnitary_uniform (n := n) (L := L)
      (blockOffsets (ι := ι) L), Ioc_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)]
    with r hbar hsu hr
  filter_upwards [hbar, hsu] with ε hbar hsu N _ W δ a hδ hδε hp hRM hn hax hM l
  have h1 : toUnitaryField (1 : LatticeLink (ι → ZMod (L * N)) ι →
      Matrix.specialUnitaryGroup n ℂ) = 1 := funext fun _ ↦ map_one _
  have hrel (x : ι → ZMod (L * N)) (Γ : List (ι × Bool)) :
      relativeContourVariable 1 W x Γ = pathHolonomy (Pi.single · 1) (toUnitaryField W)
        (torusBlockCenter L N (torusBlockIndex L N x)) Γ := by
    simp [relativeContourVariable, h1, pathHolonomy_one]
  have hax' : ∀ x, NormedSpace.IsExpBarycenter r
      (fun Γ : contourFamily (torusBlockOffset L N x) ↦
        ((relativeContourVariable 1 W x Γ : unitary (Matrix n n ℂ)) : Matrix n n ℂ)) 1 := by
    intro x
    simp only [hrel]
    by_cases hx : x ∈ Set.range (torusBlockCenter L N)
    · -- at a centre every contour is empty
      obtain ⟨z, rfl⟩ := hx
      have hq : torusBlockOffset L N (torusBlockCenter L N z) = 0 :=
        torusBlockOffset_torusBlockCenter z
      refine ⟨fun _ ↦ 0, fun _ ↦ by simpa using hr.1, fun Γ ↦ ?_, by simp⟩
      obtain ⟨w, hw⟩ := Γ
      rw [hq] at hw
      obtain ⟨o, -, -, rfl⟩ := mem_contourFamily.1 hw
      simp [axialWord_zero]
    · have hoff := torusBlockOffset_mem_blockOffsets (L := L) (N := N) x
      have hmem := hsu _ hoff N W (torusBlockCenter L N (torusBlockIndex L N x))
      have hone : contourBarycenter r ε (Pi.single · 1) (toUnitaryField W)
          (torusBlockCenter L N (torusBlockIndex L N x)) (torusBlockOffset L N x) = 1 := by
        rw [← toUnitary_specialUnitaryContourBarycenter_of_mem hmem, hax x hx, map_one]
      have hdiam : ∀ Γ₁ Γ₂ : contourFamily (torusBlockOffset L N x),
          ‖((pathHolonomy (Pi.single · 1) (toUnitaryField W)
            (torusBlockCenter L N (torusBlockIndex L N x)) Γ₁ : unitary (Matrix n n ℂ)) :
              Matrix n n ℂ) - pathHolonomy (Pi.single · 1) (toUnitaryField W)
            (torusBlockCenter L N (torusBlockIndex L N x)) Γ₂‖ < ε := fun Γ₁ Γ₂ ↦
        (norm_pathHolonomy_sub_le_of_mem_contourFamily hp hδ hoff Γ₁.2 Γ₂.2 _).trans_lt hδε
      have h := (hbar _ hoff (fun Γ : contourFamily (torusBlockOffset L N x) ↦
        pathHolonomy (Pi.single · 1) (toUnitaryField W)
          (torusBlockCenter L N (torusBlockIndex L N x)) Γ)
        (pathHolonomy (Pi.single · 1) (toUnitaryField W)
          (torusBlockCenter L N (torusBlockIndex L N x))
          (axialWord (Finset.univ : Finset ι).toList (torusBlockOffset L N x))) hdiam).1
      unfold contourBarycenter at hone
      rw [hone] at h
      simpa using h
  have hp₀ : ∀ p, ‖((plaquetteHolonomy (Pi.single · 1) (toUnitaryField
      (1 : LatticeLink (ι → ZMod (L * N)) ι → Matrix.specialUnitaryGroup n ℂ)) p :
        unitary (Matrix n n ℂ)) : Matrix n n ℂ) - 1‖ ≤ δ := fun p ↦ by
    simpa [h1, plaquetteHolonomy, squareHolonomy] using hδ
  have h := norm_sub_le_of_torusSpecialUnitaryBarycentricAxial hr.2 hax' hp₀ hp hδ hRM hn
    (a := a) (fun c ↦ by simpa [torusSpecialUnitaryBlockAverageMap_one] using hM c) l
  simpa using h

end OneStep

end LatticeGauge
