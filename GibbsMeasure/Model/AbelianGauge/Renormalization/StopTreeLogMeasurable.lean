/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberStepContinuous
public import GibbsMeasure.Model.AbelianGauge.Renormalization.BarMeanFieldRows
public import GibbsMeasure.Mathlib.Analysis.Matrix.MeasurableInverse
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CoeffMeasurable
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# The tree logarithm of the step data is measurable in the real block field

The tree logarithm `W(A; t) = V_0(t) + ∑_{n ≥ 0} T_{n+1}(V_+(t), …)/(n+1)!` at the covariance
`D_k(𝒜)⁻¹`, `𝒜 = H_k^ph A + A_χ`, of the level-`k` data (the object of
`eq_add_treeLog_sub_of_chamberTerminalDensity` and of the reference frame's `hrep`, QED3.tex
31a47c5 l.18499–18513, l.18801, l.18991–18995) is a Borel measurable function of the real block
field `A` at every mark `t`, for activities whose coefficients are measurable in the photon field.
This is the measurability in the field `x = (θ, A)` that the frame asks of its logarithm `G`
(the premise `∀ t, Measurable fun x ↦ G t x`, used to integrate over `Ω_sf`) for
`G = ∑_X 𝔓 + W - W(0)`. Every object is defined for every field (the inverses with the junk value
`0`, the tree series with the junk value `0` where it does not converge), so no invertibility or
convergence hypothesis enters: the inverse of a continuous matrix family is measurable
(`Measurable.matrix_inv`), substitutions and the connected tree functional are continuous in their
data (`continuous_repr_map_pairMap_sum`, `continuous_connectedTree`), and a series of measurable
functions is measurable (`Measurable.tsum`).

* `ChamberDirac.measurable_terminalFieldMaps_terminalCoarseMaps_apply`,
  `AffineSignedPerm.measurable_meanFieldC_coarseOperatorC_apply`,
  `AffineSignedPerm.measurable_barMeanFieldC_apply`: the field maps and the coarse operator at
  continuous link and block phases.
* `AbelianGauge.measurable_evalMatrix_apply`, `AbelianGauge.measurable_chamberFieldMaps_apply`,
  `AbelianGauge.measurable_repr_chamberStepInteraction`: the step interaction at a continuous
  connection pair.
* `AbelianGauge.measurable_repr_extendFamily`: the extension by zero of a family continuous on an
  open domain.
* `AbelianGauge.measurable_treeLog_chamberPhotonField`: the tree logarithm in the block field.
-/

@[expose] public section

noncomputable section

open Finset Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian EuclideanSpace ZMod

namespace ChamberDirac

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]

/-- **The terminal field maps and the coarse operator are measurable in continuous data**: for
continuous `R`, `Q`, `Q'`, the entries of `b (R + b Q'Q)⁻¹ Q'` and of `b - b Q H` are measurable
(the inverse with its junk value `0` where `R + b Q'Q` is singular). -/
theorem measurable_terminalFieldMaps_terminalCoarseMaps_apply {R : Θ → Matrix ι ι ℂ}
    {Q : Θ → Matrix κ ι ℂ} {Q' : Θ → Matrix ι κ ℂ} (hR : Continuous R) (hQ : Continuous Q)
    (hQ' : Continuous Q') (b : ℝ) :
    (∀ i a, Measurable fun θ ↦ terminalFieldMaps (R θ) (Q θ) (Q' θ) b i a) ∧
      ∀ a c, Measurable fun θ ↦ terminalCoarseMaps (R θ) (Q θ) (Q' θ) b a c := by
  have hF : Continuous fun θ ↦ terminalFineMaps (R θ) (Q θ) (Q' θ) b :=
    hR.add ((hQ'.matrix_mul hQ).const_smul (b : ℂ))
  have hinv := hF.measurable.matrix_inv
  have hfield : ∀ i a, Measurable fun θ ↦ terminalFieldMaps (R θ) (Q θ) (Q' θ) b i a := by
    intro i a
    simp only [terminalFieldMaps, terminalPropagatorMaps, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul]
    exact measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
      hinv.eval_matrix.mul hQ'.measurable.eval_matrix)
  refine ⟨hfield, fun a c ↦ ?_⟩
  simp only [terminalCoarseMaps, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
    smul_eq_mul]
  exact measurable_const.sub (measurable_const.mul (Finset.measurable_sum _ fun k _ ↦
    hQ.measurable.eval_matrix.mul (hfield k c)))

end ChamberDirac

namespace AffineSignedPerm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {B : Type*} [DecidableEq B] [Fintype B] (β : X → B)
  (η b μ : ℝ) {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]

/-- **The mean-field map and the coarse operator are measurable in continuous phases**: for
continuous nonvanishing link phases `z θ` and continuous block phases `ψ θ`, the entries of
`H_k(z θ, ψ θ)` and `D_k(z θ, ψ θ)` are measurable (no invertibility of `F_∞` is assumed). -/
theorem measurable_meanFieldC_coarseOperatorC_apply {z : Θ → CubicalCell X (Fin (n + 1)) 1 → ℂ}
    {ψ : Θ → X → ℂˣ} (hz : ∀ l, Continuous fun θ ↦ z θ l) (hz0 : ∀ θ l, z θ l ≠ 0)
    (hψ : ∀ x, Continuous fun θ ↦ (ψ θ x : ℂ)) :
    (∀ a c, Measurable fun θ ↦ meanFieldC p γ w ρ β η b μ (z θ) (ψ θ) a c) ∧
      ∀ a c, Measurable fun θ ↦ coarseOperatorC p γ w ρ β η b μ (z θ) (ψ θ) a c := by
  have hR := continuousOn_univ.1 (continuousOn_chamberDiracC_sum p γ w ρ η μ (S := Set.univ)
    (fun l ↦ (hz l).continuousOn) (fun θ _ l ↦ hz0 θ l))
  obtain ⟨hQ, hQ'⟩ := continuousOn_blockAverageUnits_blockLiftUnits (s := s) (n := n) β
    (S := Set.univ) (fun x ↦ (hψ x).continuousOn)
  exact ChamberDirac.measurable_terminalFieldMaps_terminalCoarseMaps_apply hR
    (continuousOn_univ.1 hQ) (continuousOn_univ.1 hQ') b

/-- **The barred field map is measurable in continuous phases** (`H̄_k(z, ψ) = H_k(z⁻¹, ψ⁻¹)` at
the transposed chamber matrices, `barMeanFieldC_eq_meanFieldC`). -/
theorem measurable_barMeanFieldC_apply (hw : ∀ r, ∑ i, w i • bondDirection r i = 0)
    {z : Θ → CubicalCell X (Fin (n + 1)) 1 → ℂ} {ψ : Θ → X → ℂˣ}
    (hz : ∀ l, Continuous fun θ ↦ z θ l) (hz0 : ∀ θ l, z θ l ≠ 0)
    (hψ : ∀ x, Continuous fun θ ↦ (ψ θ x : ℂ)) (a : (X × SignedPerm (Fin (n + 1))) × s)
    (c : B × s) :
    Measurable fun θ ↦ barMeanFieldC p γ w ρ β η b μ (z θ) (ψ θ) a c := by
  simp only [barMeanFieldC_eq_meanFieldC p γ w ρ β η b μ _ _ hw]
  refine (measurable_meanFieldC_coarseOperatorC_apply p (fun ν ↦ -(γ ν)ᵀ) w ρ β η b μ
    (z := fun θ ↦ (z θ)⁻¹) (ψ := fun θ ↦ (ψ θ)⁻¹) (fun l ↦ ?_) (fun θ l ↦ ?_) (fun x ↦ ?_)).1 a c
  · simp only [Pi.inv_apply]
    exact (hz l).inv₀ fun θ ↦ hz0 θ l
  · simp only [Pi.inv_apply]
    exact inv_ne_zero (hz0 θ l)
  · simp only [Pi.inv_apply, Units.val_inv_eq_inv_val]
    exact (hψ x).inv₀ fun θ ↦ (ψ θ x).ne_zero

end AffineSignedPerm

namespace AbelianGauge

open AffineSignedPerm Extraction

/-- **The evaluation matrix of measurable data is measurable** (the measurability twin of
`continuousOn_evalMatrix_apply`). -/
theorem measurable_evalMatrix_apply {α V C Q : Type*} [MeasurableSpace α] [Fintype C]
    {H : α → Matrix C V ℂ} {δ : α → Matrix Q C ℂ} (hH : ∀ i j, Measurable fun e ↦ H e i j)
    (hδ : ∀ i j, Measurable fun e ↦ δ e i j) (j : V) (i : C ⊕ Q) :
    Measurable fun e ↦ evalMatrix (H e) (δ e) j i := by
  rcases i with a | q
  · simpa only [evalMatrix_apply_inl] using hH a j
  · simp only [evalMatrix_apply_inr]
    exact Finset.measurable_sum _ fun c _ ↦ (hδ q c).mul (hH c j)

/-- **The extension by zero of a family continuous on an open domain has measurable
coefficients** (the continuity clause of `holomorphicActivitySpace` on the open connection domain,
`isOpen_connectionDomain`). -/
theorem measurable_repr_extendFamily {C T G : Type*} [TopologicalSpace T] [MeasurableSpace T]
    [OpensMeasurableSpace T] [Finite G] [LinearOrder G] {dom : Set T} (hdom : IsOpen dom)
    {E : Finset C → dom → ExteriorAlgebra ℂ (G → ℂ)}
    (hE : ∀ X S, Continuous fun ζ : dom ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (E X ζ) S)
    (X : Finset C) (S : Finset G) :
    Measurable fun ζ ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (extendFamily dom E X ζ) S := by
  classical
  have h : (fun ζ ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (extendFamily dom E X ζ) S) =
      dom.piecewise (fun ζ ↦ (Pi.basisFun ℂ G).ExteriorAlgebra.repr (extendFamily dom E X ζ) S)
        fun _ ↦ 0 := by
    funext ζ
    by_cases hζ : ζ ∈ dom
    · rw [Set.piecewise_eq_of_mem _ _ _ hζ]
    · rw [Set.piecewise_eq_of_notMem _ _ _ hζ, extendFamily_apply_of_notMem E hζ, map_zero,
        Finsupp.zero_apply]
  rw [h]
  exact (continuousOn_repr_extendFamily hE X S).measurable_piecewise continuousOn_const
    hdom.measurableSet

section Chamber

variable (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N] {T : ℕ} [NeZero T]

/-- **The field maps and the coarse operator of the step are measurable in a continuous
connection**: at the link phases `e^{i q B θ}` and the block phases of a continuous link field
`B θ`, the entries of `H_k`, `H̄_k` and `D_k` are measurable. -/
theorem measurable_chamberFieldMaps_apply (hT : T = L ^ k * N) (q : ℝ) {Θ : Type*}
    [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {B : Θ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ} (hB : Continuous B) :
    (∀ a c, Measurable fun θ ↦ meanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N (siteCast hT y))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q (B θ))
      (chamberSitePhase L k q (B θ)) a c) ∧
    (∀ a c, Measurable fun θ ↦ barMeanFieldC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N (siteCast hT y))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q (B θ))
      (chamberSitePhase L k q (B θ)) a c) ∧
    ∀ a c, Measurable fun θ ↦ coarseOperatorC (n := 2) (ZMod.torusCast T) chamberGamma
      ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N (siteCast hT y))
      ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk (linkPhaseC q (B θ))
      (chamberSitePhase L k q (B θ)) a c := by
  have hz : ∀ l, Continuous fun θ ↦ linkPhaseC q (B θ) l := fun l ↦ by
    have h := (analyticOnNhd_linkPhaseC_pair q 0 Set.univ l).continuousOn.comp_continuous
      (hB.prodMk continuous_const : Continuous fun θ ↦
        (B θ, (0 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))) fun _ ↦ trivial
    simpa only [Function.comp_def, add_zero] using h
  have hz0 : ∀ θ l, linkPhaseC q (B θ) l ≠ 0 := fun _ _ ↦ Complex.exp_ne_zero _
  have hψ : ∀ v, Continuous fun θ ↦ (chamberSitePhase L k q (B θ) v : ℂ) := fun v ↦ by
    have h := (analyticOnNhd_chamberSitePhase_pair L k q 0 Set.univ v).continuousOn.comp_continuous
      (hB.prodMk continuous_const : Continuous fun θ ↦
        (B θ, (0 : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ))) fun _ ↦ trivial
    simpa only [Function.comp_def, add_zero] using h
  obtain ⟨h1, h3⟩ := measurable_meanFieldC_coarseOperatorC_apply (ZMod.torusCast T) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N (siteCast hT y))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk hz hz0 hψ
  exact ⟨h1, measurable_barMeanFieldC_apply (ZMod.torusCast T) chamberGamma
    ![6, 6 * √2, 6 * √2, 6] ρ (fun y ↦ torusBlockIndex (L ^ k) N (siteCast hT y))
    ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk sum_smul_bondDirection_standard hz hz0 hψ, h3⟩

variable (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
  [LinearOrder (ActivityLeg T sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb] [DecidableEq Cb]

/-- **The coefficients of the evaluated interaction of the step are measurable in a continuous
connection pair** (QED3.tex 31a47c5 eq:rg-step-interaction-action l.10636–10646): for continuous
`𝒜 θ`, `𝒞 θ` and activities whose coefficients at `(𝒜 θ, 𝒞 θ)` are measurable, the coefficients
of `I_k^x[m, 𝓔](𝒜 θ, 𝒞 θ)` are measurable. -/
theorem measurable_repr_chamberStepInteraction (hT : T = L ^ k * N)
    (cube : ChamberSite T → Cb) (q α : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ)
    (Pol : Finset (Finset Cb))
    {𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg T sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    {Θ : Type*} [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ]
    {𝒜 C : Θ → LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ} (h𝒜 : Continuous 𝒜) (hC : Continuous C)
    (h𝓔 : ∀ X S, Measurable fun θ ↦
      (Pi.basisFun ℂ _).ExteriorAlgebra.repr (𝓔 X (𝒜 θ, C θ)) S)
    (S : Finset (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)) :
    Measurable fun θ ↦ (Pi.basisFun ℂ _).ExteriorAlgebra.repr
      (chamberStepInteraction ρ μk L k N sc hT cube q α αχ m Pol 𝓔 (𝒜 θ) (C θ)) S := by
  have hB : Continuous fun θ ↦ 𝒜 θ + C θ + chamberSeamField T αχ :=
    (h𝒜.add hC).add continuous_const
  obtain ⟨hH, hHb, -⟩ := measurable_chamberFieldMaps_apply ρ μk L k N hT q hB
  have hpair : Continuous fun θ ↦ (𝒜 θ, C θ) := h𝒜.prodMk hC
  have hδ := fun i j ↦ ((continuousOn_chamberPairQuotient_apply L k sc q α
    (chamberSeamField T αχ) Set.univ i j).1.comp_continuous hpair fun _ ↦ trivial).measurable
  have hδb := fun i j ↦ ((continuousOn_chamberPairQuotient_apply L k sc q α
    (chamberSeamField T αχ) Set.univ i j).2.comp_continuous hpair fun _ ↦ trivial).measurable
  unfold chamberStepInteraction stepInteraction
  refine measurable_repr_map_pairMap (fun i j ↦ measurable_evalMatrix_apply hH hδ i j)
    (fun i j ↦ measurable_evalMatrix_apply hHb hδb i j) (fun U ↦ ?_) S
  simp only [map_add, map_sum, Finsupp.add_apply, Finsupp.coe_finsetSum, Finset.sum_apply]
  exact measurable_const.add (Finset.measurable_sum _ fun Y _ ↦ h𝓔 Y U)

end Chamber

section TreeLog

/-- **The tree logarithm of the step data is measurable in the real block field** (QED3.tex
31a47c5 l.18499–18513, l.18801; the `W` of `eq_add_treeLog_sub_of_chamberTerminalDensity` and of
the reference frame's `hrep`): at every vacuum-free level-`k` datum, every mass `m`, activities
`𝓔` whose coefficients are measurable in the photon field, every copy family `ĉ`, every
enumeration `e` of the edge sets and every mark `t`, with `𝒞(t) = ∑_u t_u ĉ_u`,
`D(A, C) = D_k(H_k^ph A + C + A_χ)`, `I(A, t) = I_k^x[m, 𝓔](H_k^ph A, 𝒞(t))`,
`V_+(A, t) = -⟨Ψ̄, (D(A, 𝒞(t)) - D(A, 𝒞(0))) Ψ⟩ + I(A, t) - V_0(A, t)` and
`W(A, t) = V_0(A, t) + ∑_{n ≥ 0} T_{n+1}(V_+(A, t), …)/(n+1)!` at the covariance `D(A, 𝒞(0))⁻¹`,
the map `A ↦ W(A, t)` is Borel measurable. No hypothesis on the data beyond the measurability of
the activities: the inverse and the series are taken with their junk values where they are not
defined. -/
theorem measurable_treeLog_chamberPhotonField (ρ μk : ℝ) (L : ℕ) [NeZero L] (k N : ℕ)
    [NeZero N] [NeZero (L ^ k * N)] (sc : ℕ) [LinearOrder ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2))]
    [LinearOrder (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2))] {Cb : Type*} [Fintype Cb]
    [DecidableEq Cb] (cube : ChamberSite (L ^ k * N) → Cb) (q α : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (m : ℂ) (Pol : Finset (Finset Cb))
    (𝓔 : Finset Cb → (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) ×
      (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) →
        ExteriorAlgebra ℂ (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))
    (h𝓔 : ∀ X C S, Measurable fun 𝒜 ↦
      (Pi.basisFun ℂ (ActivityLeg (L ^ k * N) sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (𝓔 X (𝒜, C)) S)
    {σ : Type*} [Fintype σ] (ĉ : σ → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℝ)
    (e : ∀ n : ℕ, ∀ s : Finset (Sym2 (Fin n)), Fin #s ≃ s) (t : σ → ℂ) :
    let Cf : (σ → ℂ) → LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ :=
      fun t l ↦ ∑ u, t u * (ĉ u l : ℂ)
    let Dop : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) →
        (LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ) →
        Matrix ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ℂ :=
      fun A C ↦ coarseOperatorC (n := 2) (ZMod.torusCast (L ^ k * N)) chamberGamma
        ![6, 6 * √2, 6 * √2, 6] ρ (fun x ↦ torusBlockIndex (L ^ k) N (siteCast rfl x))
        ((L ^ k : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k) μk
        (linkPhaseC q (chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) αχ))
        (chamberSitePhase L k q
          (chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) αχ))
    let I : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (σ → ℂ) →
        ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) :=
      fun A t ↦ chamberStepInteraction ρ μk L k N sc rfl cube q α αχ m Pol 𝓔
        (chamberPhotonField L k N rfl A) (Cf t)
    let Vp : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) → (σ → ℂ) →
        ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) :=
      fun A t ↦ gaussianForm (Dop A (Cf t) - Dop A (Cf 0)) + I A t -
        algebraMap ℂ _ (algebraMapInv (I A t))
    Measurable fun A ↦ algebraMapInv (I A t) +
      ∑' n, connectedTree (Dop A (Cf 0))⁻¹ (e (n + 1)) (fun _ ↦ Vp A t) /
        ((n + 1).factorial : ℂ) := by
  intro Cf Dop I Vp
  have hph : Continuous (chamberPhotonField L k N rfl) := continuous_chamberPhotonField L k N rfl
  have hDop : ∀ C a c, Measurable fun A ↦ Dop A C a c := fun C ↦
    (measurable_chamberFieldMaps_apply ρ μk L k N rfl q
      (B := fun A ↦ chamberPhotonField L k N rfl A + C + chamberSeamField (L ^ k * N) αχ)
      ((hph.add continuous_const).add continuous_const)).2.2
  have hI : ∀ t S, Measurable fun A ↦
      (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (I A t) S := fun t S ↦
    measurable_repr_chamberStepInteraction ρ μk L k N sc rfl cube q α αχ m Pol hph
      continuous_const (fun X S ↦ (h𝓔 X (Cf t) S).comp hph.measurable) S
  have hinv : ∀ i j, Measurable fun A ↦ (Dop A (Cf 0))⁻¹ i j := fun i j ↦
    (Measurable.matrix_inv (Matrix.measurable_iff.2 (hDop (Cf 0)))).eval_matrix
  have hV0 : Measurable fun A ↦ algebraMapInv (I A t) :=
    measurable_apply_of_measurable_repr (Pi.basisFun ℂ _) (algebraMapInv (R := ℂ)).toLinearMap
      (hI t)
  have hVp : ∀ S, Measurable fun A ↦
      (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
        (Vp A t) S := by
    intro S
    have hg := measurable_repr_gaussianForm (D := fun A ↦ Dop A (Cf t) - Dop A (Cf 0))
      (fun i j ↦ (hDop (Cf t) i j).sub (hDop (Cf 0) i j)) S
    have h : (fun A ↦
        (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
          (Vp A t) S) = fun A ↦
        (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
          (gaussianForm (Dop A (Cf t) - Dop A (Cf 0))) S +
        (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
          (I A t) S - algebraMapInv (I A t) *
        (Pi.basisFun ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2)).ExteriorAlgebra.repr
          (1 : ExteriorAlgebra ℂ (((Fin 3 → ZMod N) × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ)) S := by
      funext A
      simp only [Vp, map_add, map_sub, Finsupp.add_apply, Finsupp.sub_apply,
        Algebra.algebraMap_eq_smul_one, _root_.map_smul, Finsupp.smul_apply, smul_eq_mul]
    rw [h]
    exact (hg.add (hI t S)).sub (hV0.mul_const _)
  have hT : ∀ n : ℕ, Measurable fun A ↦ connectedTree (Dop A (Cf 0))⁻¹ (e (n + 1))
      (fun _ ↦ Vp A t) / ((n + 1).factorial : ℂ) := fun n ↦
    (measurable_connectedTree (e (n + 1)) hinv (V := fun A _ ↦ Vp A t)
      fun _ S ↦ hVp S).div_const _
  exact hV0.add (Measurable.tsum hT)

end TreeLog

end AbelianGauge

/-- info:
'ChamberDirac.measurable_terminalFieldMaps_terminalCoarseMaps_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ChamberDirac.measurable_terminalFieldMaps_terminalCoarseMaps_apply

/-- info:
'AffineSignedPerm.measurable_meanFieldC_coarseOperatorC_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.measurable_meanFieldC_coarseOperatorC_apply

/-- info:
'AffineSignedPerm.measurable_barMeanFieldC_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AffineSignedPerm.measurable_barMeanFieldC_apply

/-- info:
'AbelianGauge.measurable_evalMatrix_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.measurable_evalMatrix_apply

/-- info:
'AbelianGauge.measurable_repr_extendFamily'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.measurable_repr_extendFamily

/-- info:
'AbelianGauge.measurable_chamberFieldMaps_apply'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.measurable_chamberFieldMaps_apply

/-- info:
'AbelianGauge.measurable_repr_chamberStepInteraction'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.measurable_repr_chamberStepInteraction

/-- info:
'AbelianGauge.measurable_treeLog_chamberPhotonField'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.measurable_treeLog_chamberPhotonField
