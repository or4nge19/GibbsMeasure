/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Uniform
public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Weighted

/-!
# Decay of the volume-uniform background field

T. Bałaban, CMP 102 (1985), Theorem 1, the decay part of the bounds (7)–(10): the derivative
of the volume-uniform background field (`BackgroundField/Uniform.lean`) decays exponentially
at every coarse data `b` in the ball, uniformly in the volume.

**Locality.** A function invariant under changes outside a set depends only on the values on it
(`eq_of_forall_add_single`), and so does its derivative (`fderiv_add_eq_of_forall`). The
constraint on a coarse link, its derivative and its derivative applied to a field see only the
links within `K = 2 d L + 2 L` of the block centre (`coarseLogC_apply_eq_of_eqOn`,
`fderiv_coarseLogC_apply_eq_of_eqOn`, `fderiv_coarseLogC_apply_apply_eq_of_eqOn`); the local
Wilson action at a link and its first two derivatives see only the links within `5`
(`torusDist_le_of_mem_plaquettesAt`, `localWilson_add_single_of_lt`,
`fderiv_localWilson_eq_of_eqOn`, `fderiv_fderiv_localWilson_apply_eq_of_eqOn`). Hence each
component of the nonlinear part `N` of the equations is unchanged if the unknowns are replaced,
away from that component, by others (`mergeField`; `backgroundRemainder_fst_mergeField`,
`backgroundRemainder_snd_mergeField`: radius `K` on the coarse links, `2 K + 5` on the axial
links).

**Weights.** `e^{δ d(·, y)}` on the unknowns and the equations (`weightIn`, `weightOut`, from
`weighted`, `axialWeight`, `coarseWeight`, `BackgroundField/Weighted.lean`): the bordered
inverse is bounded in these norms uniformly in the volume (`exists_norm_weightIn_borderedInv_le`,
from `exists_norm_weighted_axialBordered_le`), and by locality
`‖N x - N x'‖_w ≤ C max (‖x‖, ‖x'‖) e^{δ (2 K + 5)} ‖x - x'‖_w`
(`exp_mul_norm_mergeField_sub_le`, `norm_weightOut_backgroundRemainder_sub_le`).

**Theorems.** Every family of solutions with `‖ξ b‖ ≤ C₀ ‖b‖` is Lipschitz in the weighted
norms on a ball independent of the volume (`exists_norm_weightIn_sub_le`, from the stability
lemma `norm_sub_le_of_eq_inv_sub`), hence so is its derivative at every point
(`norm_weightIn_fderiv_le`), which in kernel form is
`‖ξ′(b) (δ_c v) (a)‖ ≤ C e^{-δ d(a, c)} ‖v‖` on axial links and coarse links
(`norm_apply_single_le_of_weightIn`). Together with `exists_uniform_backgroundField`:
`exists_uniform_backgroundField_decay`.
-/

@[expose] public section

open Filter Topology Metric

namespace LatticeGauge

/-! ### Functions that do not see a set of coordinates -/

section Invariance

/-- **A function invariant under changes outside `S` depends only on the values on `S`.** -/
theorem eq_of_forall_add_single {κ M β : Type*} [Finite κ] [DecidableEq κ] [AddCommGroup M]
    {g : (κ → M) → β} {S : Set κ} (hg : ∀ Z l a, l ∉ S → g (Z + Pi.single l a) = g Z)
    {Z Z' : κ → M} (h : ∀ l ∈ S, Z l = Z' l) : g Z = g Z' := by
  classical
  have := Fintype.ofFinite κ
  have key : ∀ F : Finset κ, (∀ l ∈ F, l ∉ S) → ∀ W,
      g (W + ∑ l ∈ F, Pi.single l (Z' l - Z l)) = g W := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | insert l F hl ih =>
      intro hF W
      rw [Finset.sum_insert hl, add_comm (Pi.single l _), ← add_assoc,
        hg _ _ _ (hF l (Finset.mem_insert_self _ _)),
        ih (fun l' hl' ↦ hF l' (Finset.mem_insert_of_mem hl')) W]
  have hZ' : Z' = Z + ∑ l ∈ Finset.univ.filter (· ∉ S), Pi.single l (Z' l - Z l) := by
    funext l
    simp only [Pi.add_apply, Finset.sum_apply, Pi.single_apply]
    rw [Finset.sum_ite_eq]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with hl
    · rw [add_zero, h l hl]
    · abel
  rw [hZ', key _ (fun l hl ↦ (Finset.mem_filter.1 hl).2)]

/-- A function invariant under a translation has a translation-invariant derivative. -/
theorem fderiv_add_eq_of_forall {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {g : E → F} {s : E} (h : ∀ Z, g (Z + s) = g Z)
    (Z : E) : fderiv ℂ g (Z + s) = fderiv ℂ g Z := by
  rw [← fderiv_comp_add_right]
  exact congrArg (fun f ↦ fderiv ℂ f Z) (funext h)

end Invariance

/-! ### Locality of the constraint and of the Wilson action -/

section Locality

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N]

/-- The constraint on `c` sees only the links within `2 d L + 2 L` of the centre of its block. -/
theorem coarseLogC_apply_eq_of_eqOn (c : LatticeLink (ι → ZMod N) ι)
    {Z Z' : LatticeLink (ι → ZMod (L * N)) ι → A}
    (h : ∀ l, torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L →
      Z l = Z' l) : coarseLogC L N Z c = coarseLogC L N Z' c := by
  have hg : ∀ (Z : LatticeLink (ι → ZMod (L * N)) ι → A) l (a : A),
      l ∉ {l : LatticeLink (ι → ZMod (L * N)) ι |
        torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L} →
      coarseLogC L N (Z + Pi.single l a) c = coarseLogC L N Z c := fun Z _ a hl ↦
    coarseLogC_add_single_of_lt Z c a (not_le.1 hl)
  exact eq_of_forall_add_single (g := fun Z ↦ coarseLogC L N Z c) hg h

/-- So does its derivative. -/
theorem fderiv_coarseLogC_apply_eq_of_eqOn (c : LatticeLink (ι → ZMod N) ι)
    {Z Z' : LatticeLink (ι → ZMod (L * N)) ι → A}
    (h : ∀ l, torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L →
      Z l = Z' l) :
    fderiv ℂ (fun Z ↦ coarseLogC L N Z c) Z = fderiv ℂ (fun Z ↦ coarseLogC L N Z c) Z' :=
  eq_of_forall_add_single (g := fderiv ℂ (fun Z ↦ coarseLogC L N Z c))
    (S := {l | torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L})
    (fun _ _ a hl ↦ fderiv_add_eq_of_forall
      (fun W ↦ coarseLogC_add_single_of_lt W c a (not_le.1 hl)) _) h

/-- The derivative of the constraint on `c` at a point of differentiability, applied to a field,
sees only the links within `2 d L + 2 L` of the centre. -/
theorem fderiv_coarseLogC_apply_apply_eq_of_eqOn (c : LatticeLink (ι → ZMod N) ι)
    {W : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hW : DifferentiableAt ℂ (fun Z ↦ coarseLogC L N Z c) W)
    {h h' : LatticeLink (ι → ZMod (L * N)) ι → A}
    (hh : ∀ l, torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L →
      h l = h' l) :
    fderiv ℂ (fun Z ↦ coarseLogC L N Z c) W h = fderiv ℂ (fun Z ↦ coarseLogC L N Z c) W h' :=
  eq_of_forall_add_single (g := fderiv ℂ (fun Z ↦ coarseLogC L N Z c) W)
    (S := {l | torusDist l.site (torusBlockCenter L N c.site) ≤ 2 * Fintype.card ι * L + 2 * L})
    (fun k l a hl ↦ by
      have h0 := fderiv_comp_single_eq_zero hW
        (fun b ↦ coarseLogC_add_single_of_lt W c b (not_le.1 hl))
      rw [map_add, show fderiv ℂ (fun Z ↦ coarseLogC L N Z c) W (Pi.single l a) = 0 from
        congrArg (fun φ ↦ φ a) h0, add_zero]) hh

omit [NeZero L] [NeZero N] in
/-- The links of the plaquettes through `l` are within `5` of `l`. -/
theorem torusDist_le_of_mem_plaquettesAt {M : ℕ} [NeZero M] {l l' : LatticeLink (ι → ZMod M) ι}
    {p : LatticePlaquette (ι → ZMod M) ι} (hp : p ∈ plaquettesAt ι (Pi.single · 1) l)
    (hl' : l' ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p)) :
    torusDist l'.site l.site ≤ 5 := by
  have hp' : l ∈ pathLinks (Pi.single · 1) p.site (plaquetteWord p) := by
    simp only [plaquettesAt, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact hp
  have h₁ : torusDist l'.site p.site ≤ 4 := by
    simpa [plaquetteWord] using torusDist_le_of_mem_pathLinks hl'
  have h₂ : torusDist p.site l.site ≤ 1 := by
    rcases site_mem_of_mem_pathLinks_plaquetteWord hp' with h | ⟨ν, h⟩
    · rw [h, torusDist_self]
      norm_num
    · rw [h]
      have := torusDist_add_single_le (l.site - Pi.single ν 1) ν
      rwa [sub_add_cancel] at this
  linarith [torusDist_triangle l'.site p.site l.site]

/-- **The local Wilson action at `l` sees only the links within `5` of `l`.** -/
theorem localWilson_add_single_of_lt (τ : A →L[ℂ] ℂ) {M : ℕ} [NeZero M]
    (Z : LatticeLink (ι → ZMod M) ι → A) {l l' : LatticeLink (ι → ZMod M) ι} (a : A)
    (hl' : 5 < torusDist l'.site l.site) :
    localWilson (Pi.single · 1) τ l (Z + Pi.single l' a) = localWilson (Pi.single · 1) τ l Z :=
  Finset.sum_congr rfl fun p hp ↦ plaquetteTerm_add_single _ τ p Z a fun hm ↦
    absurd (torusDist_le_of_mem_plaquettesAt hp hm) (not_le.2 hl')

/-- The derivative of the local Wilson action at `l` sees only the links within `5` of `l`. -/
theorem fderiv_localWilson_eq_of_eqOn (τ : A →L[ℂ] ℂ) {M : ℕ} [NeZero M]
    (l : LatticeLink (ι → ZMod M) ι) {Z Z' : LatticeLink (ι → ZMod M) ι → A}
    (h : ∀ l', torusDist l'.site l.site ≤ 5 → Z l' = Z' l') :
    fderiv ℂ (localWilson (Pi.single · 1) τ l) Z = fderiv ℂ (localWilson (Pi.single · 1) τ l) Z' :=
  eq_of_forall_add_single (g := fderiv ℂ (localWilson (Pi.single · 1) τ l))
    (S := {l' | torusDist l'.site l.site ≤ 5})
    (fun _ _ a hl ↦ fderiv_add_eq_of_forall
      (fun W ↦ localWilson_add_single_of_lt τ W a (not_le.1 hl)) _) h

/-- The Hessian of the local Wilson action at `l`, applied to a field, sees only the links
within `5` of `l`. -/
theorem fderiv_fderiv_localWilson_apply_eq_of_eqOn (τ : A →L[ℂ] ℂ) {M : ℕ} [NeZero M]
    (l : LatticeLink (ι → ZMod M) ι) (W : LatticeLink (ι → ZMod M) ι → A)
    {h h' : LatticeLink (ι → ZMod M) ι → A}
    (hh : ∀ l', torusDist l'.site l.site ≤ 5 → h l' = h' l') :
    fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ l)) W h =
      fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ l)) W h' :=
  eq_of_forall_add_single (g := fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ l)) W)
    (S := {l' | torusDist l'.site l.site ≤ 5})
    (fun k l' a hl ↦ by
      have h0 := fderiv_comp_single_eq_zero
        (analyticAt_localWilson (Pi.single · 1) τ l W).fderiv.differentiableAt
        (fun b ↦ fderiv_add_eq_of_forall
          (fun V ↦ localWilson_add_single_of_lt τ V b (not_le.1 hl)) W)
      rw [map_add, show fderiv ℂ (fderiv ℂ (localWilson (Pi.single · 1) τ l)) W
        (Pi.single l' a) = 0 from congrArg (fun φ ↦ φ a) h0, add_zero]) hh

end Locality

/-! ### Merged fields and the locality of the remainder -/

section Merge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] {o : List ι}

open Classical in
variable (L N o) in
/-- **The merged field**: `x` on the axial links in `P` and on the coarse links in `Q`, `x'`
elsewhere. -/
noncomputable def mergeField (P : Abelian.AxialLink L N o → Prop)
    (Q : LatticeLink (ι → ZMod N) ι → Prop)
    (x x' : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) :
    (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A) :=
  (fun a ↦ if P a then x.1 a else x'.1 a, fun c ↦ if Q c then x.2 c else x'.2 c)

theorem norm_mergeField_le (P : Abelian.AxialLink L N o → Prop)
    (Q : LatticeLink (ι → ZMod N) ι → Prop)
    (x x' : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) :
    ‖mergeField L N o P Q x x'‖ ≤ max ‖x‖ ‖x'‖ := by
  classical
  have h0 : 0 ≤ max ‖x‖ ‖x'‖ := (norm_nonneg x).trans (le_max_left _ _)
  rw [Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg h0).2 fun a ↦ ?_)
    ((pi_norm_le_iff_of_nonneg h0).2 fun c ↦ ?_) <;>
  simp only [mergeField] <;> split_ifs
  · exact ((norm_le_pi_norm x.1 a).trans (norm_fst_le x)).trans (le_max_left _ _)
  · exact ((norm_le_pi_norm x'.1 a).trans (norm_fst_le x')).trans (le_max_right _ _)
  · exact ((norm_le_pi_norm x.2 c).trans (norm_snd_le x)).trans (le_max_left _ _)
  · exact ((norm_le_pi_norm x'.2 c).trans (norm_snd_le x')).trans (le_max_right _ _)

theorem axialEmbed_mergeField_apply {P : Abelian.AxialLink L N o → Prop}
    (Q : LatticeLink (ι → ZMod N) ι → Prop)
    (x x' : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A))
    {l : LatticeLink (ι → ZMod (L * N)) ι} (hl : ∀ h : l ∉ Abelian.treeLinks L N o, P ⟨l, h⟩) :
    axialEmbed A L N o (mergeField L N o P Q x x').1 l = axialEmbed A L N o x.1 l := by
  classical
  by_cases h : l ∈ Abelian.treeLinks L N o
  · rw [axialEmbed_apply_of_mem _ h, axialEmbed_apply_of_mem _ h]
  · rw [show l = (⟨l, h⟩ : Abelian.AxialLink L N o).1 from rfl, axialEmbed_apply_val,
      axialEmbed_apply_val]
    simp [mergeField, hl h]

theorem matrixAct_axialBlockAverage_apply_eq_fderiv (Y : Abelian.AxialLink L N o → A)
    (c : LatticeLink (ι → ZMod N) ι) :
    matrixAct (Abelian.axialBlockAverage L N o) Y c =
      fderiv ℂ (fun Z ↦ coarseLogC L N Z c) 0 (axialEmbed A L N o Y) := by
  rw [← linearAverageC_axialEmbed, ← fderiv_coarseLogC_zero_apply,
    fderiv_apply analyticAt_coarseLogC_zero.differentiableAt c]
  rfl

variable [FiniteDimensional ℂ A] {τ : A →L[ℂ] ℂ}

/-- **Locality of the constraint part of the remainder**: on the coarse link `c` it sees only
the axial links within `2 d L + 2 L` of the centre of the block. -/
theorem backgroundRemainder_fst_mergeField {P : Abelian.AxialLink L N o → Prop}
    (Q : LatticeLink (ι → ZMod N) ι → Prop)
    (x x' : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A))
    (c : LatticeLink (ι → ZMod N) ι)
    (hP : ∀ a : Abelian.AxialLink L N o, torusDist a.1.site (torusBlockCenter L N c.site) ≤
      2 * Fintype.card ι * L + 2 * L → P a) :
    (backgroundRemainder A L N o τ (mergeField L N o P Q x x')).1 c =
      (backgroundRemainder A L N o τ x).1 c := by
  have hE : ∀ l, torusDist l.site (torusBlockCenter L N c.site) ≤
      2 * Fintype.card ι * L + 2 * L →
      axialEmbed A L N o (mergeField L N o P Q x x').1 l = axialEmbed A L N o x.1 l :=
    fun l hl ↦ axialEmbed_mergeField_apply Q x x' fun h ↦ hP ⟨l, h⟩ hl
  simp only [backgroundRemainder, Pi.sub_apply]
  rw [matrixAct_axialBlockAverage_apply_eq_fderiv, matrixAct_axialBlockAverage_apply_eq_fderiv,
    coarseLogC_apply_eq_of_eqOn c hE, fderiv_coarseLogC_apply_apply_eq_of_eqOn c
      (differentiableAt_pi.1 analyticAt_coarseLogC_zero.differentiableAt c) hE]

/-- **Locality of the Euler–Lagrange part of the remainder**: on the axial link `a` it sees only
the axial links within `2 (2 d L + 2 L) + 5` of `a` and the coarse links whose blocks have
their centres within `2 d L + 2 L` of `a`. -/
theorem backgroundRemainder_snd_mergeField {R : ℝ} (hR : 0 < R)
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ coarseLogC L N Z c) (ball 0 R))
    {P : Abelian.AxialLink L N o → Prop} {Q : LatticeLink (ι → ZMod N) ι → Prop}
    {x x' : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)}
    (hx : ‖x‖ ≤ R / 4) (hx' : ‖x'‖ ≤ R / 4) (a : Abelian.AxialLink L N o)
    (hP : ∀ a' : Abelian.AxialLink L N o, torusDist a'.1.site a.1.site ≤
      2 * (2 * Fintype.card ι * L + 2 * L) + 5 → P a')
    (hQ : ∀ c : LatticeLink (ι → ZMod N) ι, torusDist a.1.site (torusBlockCenter L N c.site) ≤
      2 * Fintype.card ι * L + 2 * L → Q c) :
    (backgroundRemainder A L N o τ (mergeField L N o P Q x x')).2 a =
      (backgroundRemainder A L N o τ x).2 a := by
  set K : ℝ := 2 * Fintype.card ι * L + 2 * L
  have hK : 0 ≤ K := by positivity
  set l := a.1
  have hE : ∀ l', torusDist l'.site l.site ≤ 2 * K + 5 →
      axialEmbed A L N o (mergeField L N o P Q x x').1 l' = axialEmbed A L N o x.1 l' :=
    fun l' hl' ↦ axialEmbed_mergeField_apply Q x x' fun h ↦ hP ⟨l', h⟩ hl'
  have hm : ‖mergeField L N o P Q x x'‖ ≤ R / 4 := (norm_mergeField_le P Q x x').trans
    (max_le hx hx')
  have hZ : ‖axialEmbed A L N o x.1‖ ≤ R / 4 :=
    ((norm_axialEmbed_le _).trans (norm_fst_le x)).trans hx
  have hZ' : ‖axialEmbed A L N o (mergeField L N o P Q x x').1‖ ≤ R / 4 :=
    ((norm_axialEmbed_le _).trans (norm_fst_le _)).trans hm
  simp only [backgroundRemainder]
  congr 1
  simp only [ContinuousLinearMap.sub_comp, fderiv_wilsonActionC_comp_single,
    fderiv_fderiv_wilsonActionC_apply_comp_single]
  have h₅ : ∀ l', torusDist l'.site l.site ≤ 5 →
      axialEmbed A L N o (mergeField L N o P Q x x').1 l' = axialEmbed A L N o x.1 l' :=
    fun l' hl' ↦ hE l' (by linarith)
  rw [fderiv_localWilson_eq_of_eqOn τ l h₅, fderiv_fderiv_localWilson_apply_eq_of_eqOn τ l 0 h₅]
  congr 1
  ext1 v
  rw [← ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.sub_comp,
    pairing_comp_fderiv_coarseLogC_apply hC hR hZ', pairing_comp_fderiv_coarseLogC_apply hC hR hZ]
  refine Finset.sum_congr rfl fun c hc ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
  have hμ : (mergeField L N o P Q x x').2 c = x.2 c := by
    classical
    simp [mergeField, hQ c hc]
  have hD : fderiv ℂ (fun Z ↦ coarseLogC L N Z c) (axialEmbed A L N o (mergeField L N o P Q x x').1)
      = fderiv ℂ (fun Z ↦ coarseLogC L N Z c) (axialEmbed A L N o x.1) :=
    fderiv_coarseLogC_apply_eq_of_eqOn c fun l' hl' ↦ hE l' (by
      have := torusDist_triangle l'.site (torusBlockCenter L N c.site) l.site
      rw [torusDist_comm (torusBlockCenter L N c.site)] at this
      linarith)
  rw [hμ, hD]

end Merge

/-! ### Exponential weights -/

section Weights

/-- Multiplication by real weights, as a continuous linear map. -/
noncomputable def weightedCLM {n F : Type*} [Fintype n] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (w : n → ℝ) : (n → F) →L[ℂ] (n → F) :=
  ContinuousLinearMap.pi fun i ↦ w i • ContinuousLinearMap.proj i

theorem weightedCLM_apply {n F : Type*} [Fintype n] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (w : n → ℝ) (v : n → F) : weightedCLM w v = weighted w v :=
  rfl

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L N : ℕ} [NeZero L]
  [NeZero N] {o : List ι}

variable (A L N o) in
/-- The exponential weights `e^{δ d(·, y)}` on the unknowns `(Y, μ)`. -/
noncomputable def weightIn (δ : ℝ) (y : ι → ZMod (L * N)) :
    ((Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) →L[ℂ]
      ((Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) :=
  ContinuousLinearMap.prod (weightedCLM (axialWeight L N o δ y) ∘L ContinuousLinearMap.fst ℂ _ _)
    (weightedCLM (coarseWeight L N δ y) ∘L ContinuousLinearMap.snd ℂ _ _)

variable (A L N o) in
/-- The exponential weights `e^{δ d(·, y)}` on the equations `(b, ρ)`. -/
noncomputable def weightOut (δ : ℝ) (y : ι → ZMod (L * N)) :
    ((LatticeLink (ι → ZMod N) ι → A) × (Abelian.AxialLink L N o → A)) →L[ℂ]
      ((LatticeLink (ι → ZMod N) ι → A) × (Abelian.AxialLink L N o → A)) :=
  ContinuousLinearMap.prod (weightedCLM (coarseWeight L N δ y) ∘L ContinuousLinearMap.fst ℂ _ _)
    (weightedCLM (axialWeight L N o δ y) ∘L ContinuousLinearMap.snd ℂ _ _)

theorem weightIn_apply (δ : ℝ) (y : ι → ZMod (L * N))
    (x : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) :
    weightIn A L N o δ y x =
      (weighted (axialWeight L N o δ y) x.1, weighted (coarseWeight L N δ y) x.2) :=
  rfl

theorem weightOut_apply (δ : ℝ) (y : ι → ZMod (L * N))
    (z : (LatticeLink (ι → ZMod N) ι → A) × (Abelian.AxialLink L N o → A)) :
    weightOut A L N o δ y z =
      (weighted (coarseWeight L N δ y) z.1, weighted (axialWeight L N o δ y) z.2) :=
  rfl

/-- **The bordered inverse in weighted norms**, uniformly in the volume. -/
theorem exists_norm_weightIn_borderedInv_le (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) : ∃ C δ : ℝ, 0 ≤ C ∧ 0 < δ ∧ ∀ (N : ℕ) [NeZero N]
      (y : ι → ZMod (L * N)) (z : (LatticeLink (ι → ZMod N) ι → A) × (Abelian.AxialLink L N o → A)),
      ‖weightIn A L N o δ y (borderedInv A L N o z)‖ ≤ C * ‖weightOut A L N o δ y z‖ := by
  obtain ⟨C, δ, hC, hδ, h⟩ := exists_norm_weighted_axialBordered_le (o := o) L ho ho'
  refine ⟨2 * C, δ, by positivity, hδ, fun N _ y z ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := h N y z.1 z.2
  have hz : ‖weighted (coarseWeight L N δ y) z.1‖ + ‖weighted (axialWeight L N o δ y) z.2‖ ≤
      2 * ‖weightOut A L N o δ y z‖ := by
    have e₁ : ‖weighted (coarseWeight L N δ y) z.1‖ ≤ ‖weightOut A L N o δ y z‖ :=
      norm_fst_le (weightOut A L N o δ y z)
    have e₂ : ‖weighted (axialWeight L N o δ y) z.2‖ ≤ ‖weightOut A L N o δ y z‖ :=
      norm_snd_le (weightOut A L N o δ y z)
    linarith
  rw [weightIn_apply, borderedInv_apply, Prod.norm_def]
  refine max_le (h₁.trans ?_) (h₂.trans ?_) <;> nlinarith

/-- **Merging in weighted norms**: the field equal to `x` near the site `s` and to `x'`
elsewhere differs from `x'` by at most `e^{δ r} e^{-δ d(s, y)}` times the weighted norm of
`x - x'`. -/
theorem exp_mul_norm_mergeField_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (y s : ι → ZMod (L * N)) (r : ℝ)
    (x x' : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) :
    Real.exp (δ * torusDist s y) * ‖mergeField L N o (fun a ↦ torusDist a.1.site s ≤ r)
      (fun c ↦ torusDist s (torusBlockCenter L N c.site) ≤ r) x x' - x'‖ ≤
        Real.exp (δ * r) * ‖weightIn A L N o δ y (x - x')‖ := by
  classical
  set W := ‖weightIn A L N o δ y (x - x')‖
  have hW0 : 0 ≤ W := norm_nonneg _
  have hW₁ : ‖weighted (axialWeight L N o δ y) (x - x').1‖ ≤ W :=
    norm_fst_le (weightIn A L N o δ y (x - x'))
  have hW₂ : ‖weighted (coarseWeight L N δ y) (x - x').2‖ ≤ W :=
    norm_snd_le (weightIn A L N o δ y (x - x'))
  have key : ‖mergeField L N o (fun a ↦ torusDist a.1.site s ≤ r)
      (fun c ↦ torusDist s (torusBlockCenter L N c.site) ≤ r) x x' - x'‖ ≤
        Real.exp (δ * r - δ * torusDist s y) * W := by
    have h0 : 0 ≤ Real.exp (δ * r - δ * torusDist s y) * W := by positivity
    rw [Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg h0).2 fun a ↦ ?_)
      ((pi_norm_le_iff_of_nonneg h0).2 fun c ↦ ?_)
    · simp only [Prod.fst_sub, Pi.sub_apply, mergeField]
      split_ifs with ha
      · have h := norm_le_exp_neg_mul_of_norm_weighted_le
          (f := fun a : Abelian.AxialLink L N o ↦ torusDist a.1.site y) hW₁ a
        refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hW0)
        have := torusDist_triangle s a.1.site y
        rw [torusDist_comm s a.1.site] at this
        nlinarith
      · rw [sub_self, norm_zero]
        exact h0
    · simp only [Prod.snd_sub, Pi.sub_apply, mergeField]
      split_ifs with hc
      · have h := norm_le_exp_neg_mul_of_norm_weighted_le
          (f := fun c : LatticeLink (ι → ZMod N) ι ↦ torusDist (torusBlockCenter L N c.site) y)
          hW₂ c
        refine h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) hW0)
        have := torusDist_triangle s (torusBlockCenter L N c.site) y
        nlinarith
      · rw [sub_self, norm_zero]
        exact h0
  calc Real.exp (δ * torusDist s y) * ‖mergeField L N o (fun a ↦ torusDist a.1.site s ≤ r)
        (fun c ↦ torusDist s (torusBlockCenter L N c.site) ≤ r) x x' - x'‖
      ≤ Real.exp (δ * torusDist s y) * (Real.exp (δ * r - δ * torusDist s y) * W) := by gcongr
    _ = Real.exp (δ * r) * W := by
        rw [← mul_assoc, ← Real.exp_add]
        ring_nf

end Weights

/-! ### The remainder in weighted norms -/

section WeightedRemainder

variable {ι A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [Fintype ι] [LinearOrder ι]
  {L N : ℕ} [NeZero L] [NeZero N] {o : List ι} {τ : A →L[ℂ] ℂ}

/-- **The quadratic Lipschitz bound of the remainder in weighted norms**: by locality, each
component of `N x - N x'` is that of `N x̃ - N x'` for a field `x̃` equal to `x` within
`2 (2 d L + 2 L) + 5` of the component and to `x'` elsewhere, so the sup-norm bound transfers
to the weights `e^{δ d(·, y)}` at the price of `e^{δ (2 (2 d L + 2 L) + 5)}`. -/
theorem norm_weightOut_backgroundRemainder_sub_le {R CN δ : ℝ} (hR : 0 < R)
    (hC : ∀ c, AnalyticOnNhd ℂ
      (fun Z : LatticeLink (ι → ZMod (L * N)) ι → A ↦ coarseLogC L N Z c) (ball 0 R))
    (hδ : 0 ≤ δ) (hCN : 0 ≤ CN)
    (hlip : ∀ x ∈ closedBall (0 : (Abelian.AxialLink L N o → A) ×
        (LatticeLink (ι → ZMod N) ι → A)) (R / 4 / 2), ∀ x' ∈ closedBall (0 :
          (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)) (R / 4 / 2),
      ‖backgroundRemainder A L N o τ x - backgroundRemainder A L N o τ x'‖ ≤
        CN * max ‖x‖ ‖x'‖ * ‖x - x'‖)
    (y : ι → ZMod (L * N))
    {x x' : (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)}
    (hx : ‖x‖ ≤ R / 4 / 2) (hx' : ‖x'‖ ≤ R / 4 / 2) :
    ‖weightOut A L N o δ y (backgroundRemainder A L N o τ x - backgroundRemainder A L N o τ x')‖
      ≤ CN * max ‖x‖ ‖x'‖ * Real.exp (δ * (2 * (2 * Fintype.card ι * L + 2 * L) + 5)) *
        ‖weightIn A L N o δ y (x - x')‖ := by
  set K : ℝ := 2 * Fintype.card ι * L + 2 * L
  have hK : 0 ≤ K := by positivity
  set ρ := max ‖x‖ ‖x'‖
  have hρ0 : 0 ≤ ρ := (norm_nonneg x).trans (le_max_left _ _)
  set W := ‖weightIn A L N o δ y (x - x')‖
  have hW0 : 0 ≤ W := norm_nonneg _
  have hRHS : 0 ≤ CN * ρ * Real.exp (δ * (2 * K + 5)) * W := by positivity
  have hcomp (s : ι → ZMod (L * N)) (r : ℝ) (hr : r ≤ 2 * K + 5) :
      Real.exp (δ * torusDist s y) * ‖backgroundRemainder A L N o τ
          (mergeField L N o (fun a ↦ torusDist a.1.site s ≤ r)
            (fun c ↦ torusDist s (torusBlockCenter L N c.site) ≤ r) x x') -
        backgroundRemainder A L N o τ x'‖ ≤ CN * ρ * Real.exp (δ * (2 * K + 5)) * W := by
    set x₁ := mergeField L N o (fun a ↦ torusDist a.1.site s ≤ r)
      (fun c ↦ torusDist s (torusBlockCenter L N c.site) ≤ r) x x'
    have hx₁ : ‖x₁‖ ≤ ρ := norm_mergeField_le _ _ x x'
    have hl := hlip x₁ (mem_closedBall_zero_iff.2 (hx₁.trans (max_le hx hx'))) x'
      (mem_closedBall_zero_iff.2 hx')
    have hmax : max ‖x₁‖ ‖x'‖ ≤ ρ := max_le hx₁ (le_max_right _ _)
    have hm := exp_mul_norm_mergeField_sub_le (A := A) (o := o) hδ y s r x x'
    calc Real.exp (δ * torusDist s y) * ‖backgroundRemainder A L N o τ x₁ -
          backgroundRemainder A L N o τ x'‖
        ≤ Real.exp (δ * torusDist s y) * (CN * ρ * ‖x₁ - x'‖) := by
          gcongr
          exact hl.trans (by gcongr)
      _ = CN * ρ * (Real.exp (δ * torusDist s y) * ‖x₁ - x'‖) := by ring
      _ ≤ CN * ρ * (Real.exp (δ * r) * W) := by gcongr
      _ ≤ CN * ρ * Real.exp (δ * (2 * K + 5)) * W := by
          rw [← mul_assoc]
          gcongr
  rw [weightOut_apply, Prod.norm_def]
  dsimp only
  refine max_le ((pi_norm_le_iff_of_nonneg hRHS).2 fun c ↦ ?_)
    ((pi_norm_le_iff_of_nonneg hRHS).2 fun a ↦ ?_)
  · have hpos : 0 < coarseWeight L N δ y c := Real.exp_pos _
    rw [weighted_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    have hloc : (backgroundRemainder A L N o τ x - backgroundRemainder A L N o τ x').1 c =
        (backgroundRemainder A L N o τ (mergeField L N o
          (fun a ↦ torusDist a.1.site (torusBlockCenter L N c.site) ≤ K)
          (fun c' ↦ torusDist (torusBlockCenter L N c.site) (torusBlockCenter L N c'.site) ≤ K)
            x x') - backgroundRemainder A L N o τ x').1 c := by
      simp only [Prod.fst_sub, Pi.sub_apply]
      rw [backgroundRemainder_fst_mergeField _ x x' c fun a ha ↦ ha]
    rw [hloc]
    exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ c).trans (norm_fst_le _))
      (Real.exp_pos _).le).trans (hcomp _ K (by linarith))
  · have hpos : 0 < axialWeight L N o δ y a := Real.exp_pos _
    rw [weighted_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hpos]
    have hloc : (backgroundRemainder A L N o τ x - backgroundRemainder A L N o τ x').2 a =
        (backgroundRemainder A L N o τ (mergeField L N o
          (fun a' ↦ torusDist a'.1.site a.1.site ≤ 2 * K + 5)
          (fun c ↦ torusDist a.1.site (torusBlockCenter L N c.site) ≤ 2 * K + 5)
            x x') - backgroundRemainder A L N o τ x').2 a := by
      simp only [Prod.snd_sub, Pi.sub_apply]
      rw [backgroundRemainder_snd_mergeField hR hC (by linarith) (by linarith) a
        (fun a' ha' ↦ ha') fun c hc ↦ by linarith]
    rw [hloc]
    exact (mul_le_mul_of_nonneg_left ((norm_le_pi_norm _ a).trans (norm_snd_le _))
      (Real.exp_pos _).le).trans (hcomp _ (2 * K + 5) le_rfl)

end WeightedRemainder

/-! ### Decay of the background field and of its derivative -/

section Decay

variable {ι A : Type*} [CStarAlgebra A] [FiniteDimensional ℂ A] [Fintype ι] [LinearOrder ι]
  {o : List ι}

omit [FiniteDimensional ℂ A] in
theorem norm_weightOut_mk_zero {L N : ℕ} [NeZero L] [NeZero N] (δ : ℝ) (y : ι → ZMod (L * N))
    (B : LatticeLink (ι → ZMod N) ι → A) :
    ‖weightOut A L N o δ y (B, 0)‖ = ‖weighted (coarseWeight L N δ y) B‖ := by
  rw [weightOut_apply, Prod.norm_def]
  dsimp only
  rw [weighted_zero, norm_zero, max_eq_left (norm_nonneg _)]

/-- **The solutions of the background-field equations are Lipschitz in weighted norms**,
uniformly in the volume: for every bound `‖ξ b‖ ≤ C₀ ‖b‖` and radius `ε₀` there are
`0 < ε ≤ ε₀`, `C ≥ 0` and `δ > 0` depending on `d`, `L`, `A`, `τ`, `C₀` and `ε₀` only such
that on every torus every family `ξ` of solutions with `‖ξ b‖ ≤ C₀ ‖b‖` on the ball of radius
`ε` satisfies, for every site `y`,
`sup_j e^{δ d(j, y)} ‖(ξ b - ξ b')(j)‖ ≤ C sup_c e^{δ d(c, y)} ‖(b - b')(c)‖`
(`norm_sub_le_of_eq_inv_sub`, from `exists_norm_weightIn_borderedInv_le` and
`norm_weightOut_backgroundRemainder_sub_le`). -/
theorem exists_norm_weightIn_sub_le (L : ℕ) [NeZero L] (ho : o.Nodup) (ho' : ∀ μ, μ ∈ o)
    (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) (C₀ : ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε C δ : ℝ, 0 < ε ∧ ε ≤ ε₀ ∧ 0 ≤ C ∧ 0 < δ ∧ ∀ (N : ℕ) [NeZero N]
      (ξ : (LatticeLink (ι → ZMod N) ι → A) →
        (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)),
      (∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → A) ε,
        IsBackgroundFieldEq A L N o τ b (ξ b) ∧ ‖ξ b‖ ≤ C₀ * ‖b‖) →
      ∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → A) ε,
      ∀ b' ∈ ball (0 : LatticeLink (ι → ZMod N) ι → A) ε, ∀ y : ι → ZMod (L * N),
        ‖weightIn A L N o δ y (ξ b - ξ b')‖ ≤
          C * ‖weighted (coarseWeight L N δ y) (b - b')‖ := by
  obtain ⟨CW, δ, hCW, hδ, hWK⟩ := exists_norm_weightIn_borderedInv_le (A := A) (o := o) L ho ho'
  obtain ⟨R, CN, hR, hCN, hN⟩ := exists_backgroundRemainder_lipschitz A o L τ
  set E₅ := Real.exp (δ * (2 * (2 * Fintype.card ι * L + 2 * L) + 5))
  set C₁ := |C₀| + 1
  have hC₁ : 0 < C₁ := by positivity
  set ε := min ε₀ (min (R / 4 / 2 / C₁) (1 / (4 * (CW + 1) * (CN + 1) * E₅ * C₁)))
  have hε : 0 < ε := lt_min hε₀ (lt_min (by positivity) (by positivity))
  refine ⟨ε, 2 * CW, δ, hε, min_le_left _ _, by positivity, hδ, fun N _ ξ hξ b hb b' hb' y ↦ ?_⟩
  obtain ⟨hC, -, hlip⟩ := hN N
  have hbound (b : LatticeLink (ι → ZMod N) ι → A) (hb : b ∈ ball 0 ε) : ‖ξ b‖ ≤ C₁ * ε := by
    have hb₁ : ‖b‖ ≤ ε := (mem_ball_zero_iff.1 hb).le
    calc ‖ξ b‖ ≤ C₀ * ‖b‖ := (hξ b hb).2
      _ ≤ |C₀| * ‖b‖ := by gcongr; exact le_abs_self _
      _ ≤ C₁ * ε := by gcongr; linarith
  have hsmall (b : LatticeLink (ι → ZMod N) ι → A) (hb : b ∈ ball 0 ε) : ‖ξ b‖ ≤ R / 4 / 2 := by
    have h₁ : ε ≤ R / 4 / 2 / C₁ := (min_le_right _ _).trans (min_le_left _ _)
    calc ‖ξ b‖ ≤ C₁ * ε := hbound b hb
      _ ≤ C₁ * (R / 4 / 2 / C₁) := by gcongr
      _ = R / 4 / 2 := by field_simp
  have hfix (b : LatticeLink (ι → ZMod N) ι → A) (hb : b ∈ ball 0 ε) :
      ξ b = borderedInv A L N o ((b, 0) - backgroundRemainder A L N o τ (ξ b)) := by
    have h := (borderedOp_add_backgroundRemainder_eq_iff hτ hfaith b (ξ b)).2 (hξ b hb).1
    rw [← h, add_sub_cancel_right, borderedInv_borderedOp ho ho']
  have hρ : max ‖ξ b‖ ‖ξ b'‖ ≤ C₁ * ε := max_le (hbound b hb) (hbound b' hb')
  have hs : CW * (CN * max ‖ξ b‖ ‖ξ b'‖ * E₅) ≤ 1 / 2 := by
    have h₁ : ε ≤ 1 / (4 * (CW + 1) * (CN + 1) * E₅ * C₁) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hE : 0 < E₅ := Real.exp_pos _
    calc CW * (CN * max ‖ξ b‖ ‖ξ b'‖ * E₅)
        ≤ (CW + 1) * ((CN + 1) * (C₁ * ε) * E₅) := by
          gcongr
          · linarith
          · linarith
      _ ≤ (CW + 1) * ((CN + 1) * (C₁ * (1 / (4 * (CW + 1) * (CN + 1) * E₅ * C₁))) * E₅) := by
          gcongr
      _ = 1 / 4 := by field_simp
      _ ≤ 1 / 2 := by norm_num
  have key := norm_sub_le_of_eq_inv_sub
    (Kinv := (borderedInv A L N o).toLinearMap.toAddMonoidHom)
    (N := backgroundRemainder A L N o τ)
    (Φ := (weightIn A L N o δ y).toLinearMap.toAddMonoidHom)
    (Ψ := (weightOut A L N o δ y).toLinearMap.toAddMonoidHom) (hfix b hb) (hfix b' hb') hCW
    (fun z ↦ hWK N y z)
    (norm_weightOut_backgroundRemainder_sub_le hR hC hδ.le hCN hlip y (hsmall b hb)
      (hsmall b' hb')) hs
  refine key.trans (le_of_eq ?_)
  change 2 * CW * ‖weightOut A L N o δ y ((b, 0) - (b', 0))‖ = _
  rw [Prod.mk_sub_mk, sub_zero, norm_weightOut_mk_zero]

omit [FiniteDimensional ℂ A] in
/-- **Weighted bounds on the derivative**: if the solutions are Lipschitz in the weighted norms
on a ball, so is their derivative at every point of the ball. -/
theorem norm_weightIn_fderiv_le {L N : ℕ} [NeZero L] [NeZero N]
    {ξ : (LatticeLink (ι → ZMod N) ι → A) →
      (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)} {ε C δ : ℝ}
    (y : ι → ZMod (L * N)) (hC : 0 ≤ C) (hξan : AnalyticOnNhd ℂ ξ (ball 0 ε))
    (hw : ∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → A) ε,
      ∀ b' ∈ ball (0 : LatticeLink (ι → ZMod N) ι → A) ε,
        ‖weightIn A L N o δ y (ξ b - ξ b')‖ ≤ C * ‖weighted (coarseWeight L N δ y) (b - b')‖)
    {b : LatticeLink (ι → ZMod N) ι → A} (hb : b ∈ ball 0 ε)
    (β : LatticeLink (ι → ZMod N) ι → A) :
    ‖weightIn A L N o δ y (fderiv ℂ ξ b β)‖ ≤ C * ‖weighted (coarseWeight L N δ y) β‖ := by
  have hl : HasDerivAt (fun t : ℂ ↦ b + t • β) β 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const β).const_add b
  have hξd : HasFDerivAt ξ (fderiv ℂ ξ b) (b + (0 : ℂ) • β) := by
    rw [zero_smul, add_zero]
    exact (hξan b hb).differentiableAt.hasFDerivAt
  have hg := (weightIn A L N o δ y).hasFDerivAt.comp_hasDerivAt (0 : ℂ)
    (hξd.comp_hasDerivAt (0 : ℂ) hl)
  refine hg.le_of_lip' (mul_nonneg hC (norm_nonneg _)) ?_
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), b + t • β ∈ ball (0 : LatticeLink (ι → ZMod N) ι → A) ε :=
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa using isOpen_ball.mem_nhds hb)
  filter_upwards [hev] with t ht
  simp only [Function.comp_apply, zero_smul, add_zero, sub_zero]
  rw [← map_sub]
  refine (hw _ ht b hb).trans (le_of_eq ?_)
  rw [add_sub_cancel_left, ← weightedCLM_apply, map_smul, norm_smul, weightedCLM_apply]
  ring

omit [FiniteDimensional ℂ A] in
/-- **Kernel decay read off from the weighted bound**: if the weighted norms of `η β` are at most
`C` times those of `β` for every site, then `‖η (δ_c v) (a)‖ ≤ C e^{-δ d(a, c)} ‖v‖` on the axial
links and `‖η (δ_c v) (c')‖ ≤ C e^{-δ d(c', c)} ‖v‖` on the coarse links. -/
theorem norm_apply_single_le_of_weightIn {L N : ℕ} [NeZero L] [NeZero N] {δ C : ℝ}
    {η : (LatticeLink (ι → ZMod N) ι → A) →
      (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A)}
    (hη : ∀ (y : ι → ZMod (L * N)) β,
      ‖weightIn A L N o δ y (η β)‖ ≤ C * ‖weighted (coarseWeight L N δ y) β‖)
    (c : LatticeLink (ι → ZMod N) ι) (v : A) :
    (∀ a : Abelian.AxialLink L N o, ‖(η (Pi.single c v)).1 a‖ ≤
      Real.exp (-(δ * torusDist a.1.site (torusBlockCenter L N c.site))) * (C * ‖v‖)) ∧
    ∀ c' : LatticeLink (ι → ZMod N) ι, ‖(η (Pi.single c v)).2 c'‖ ≤
      Real.exp (-(δ * torusDist (torusBlockCenter L N c'.site) (torusBlockCenter L N c.site))) *
        (C * ‖v‖) := by
  set y := torusBlockCenter L N c.site
  have hβ : ‖weighted (coarseWeight L N δ y) (Pi.single c v)‖ = ‖v‖ := by
    rw [weighted_single, coarseWeight_apply_self, one_smul, Pi.norm_single]
  have h := hη y (Pi.single c v)
  rw [hβ] at h
  refine ⟨fun a ↦ ?_, fun c' ↦ ?_⟩
  · exact norm_le_exp_neg_mul_of_norm_weighted_le
      (f := fun a : Abelian.AxialLink L N o ↦ torusDist a.1.site y)
      ((norm_fst_le (weightIn A L N o δ y (η (Pi.single c v)))).trans h) a
  · exact norm_le_exp_neg_mul_of_norm_weighted_le
      (f := fun c : LatticeLink (ι → ZMod N) ι ↦ torusDist (torusBlockCenter L N c.site) y)
      ((norm_snd_le (weightIn A L N o δ y (η (Pi.single c v)))).trans h) c'

/-- **The volume-uniform background field with decay** (T. Bałaban, CMP 102 (1985),
Theorem 1 with the bounds (7)–(10), one averaging step on the torus `(ℤ/LN)^ι`). For a faithful
trace `τ` on a finite-dimensional C⋆-algebra `A` and an ordering `o` of all directions there
are `ε, r, δ > 0` and `C ≥ 0`, depending on `d`, `L`, `A` and `τ` only, such that on every
torus there is `ξ`, analytic on the ball of radius `ε` of the complex coarse data, with:
`ξ b` solves the background-field equations, `‖ξ b‖ ≤ C ‖b‖`,
`‖ξ b - (H b, Λ b)‖ ≤ C ‖b‖²`, `ξ b` is the only solution in the ball of radius `r`, and at
every such `b` the derivative decays exponentially: for every site `y`,
`sup_j e^{δ d(j, y)} ‖(ξ′(b) β)(j)‖ ≤ C sup_c e^{δ d(c, y)} ‖β(c)‖`
(kernel form: `norm_apply_single_le_of_weightIn`). -/
theorem exists_uniform_backgroundField_decay (L : ℕ) [NeZero L] (ho : o.Nodup)
    (ho' : ∀ μ, μ ∈ o) (τ : A →L[ℂ] ℂ) (hτ : ∀ a b, τ (a * b) = τ (b * a))
    (hfaith : ∀ a : A, τ (a * star a) = 0 → a = 0) :
    ∃ ε r C δ : ℝ, 0 < ε ∧ 0 < r ∧ 0 ≤ C ∧ 0 < δ ∧ ∀ (N : ℕ) [NeZero N],
      ∃ ξ : (LatticeLink (ι → ZMod N) ι → A) →
          (Abelian.AxialLink L N o → A) × (LatticeLink (ι → ZMod N) ι → A),
        AnalyticOnNhd ℂ ξ (ball 0 ε) ∧ ∀ b ∈ ball (0 : LatticeLink (ι → ZMod N) ι → A) ε,
          IsBackgroundFieldEq A L N o τ b (ξ b) ∧ ‖ξ b‖ ≤ C * ‖b‖ ∧
          ‖ξ b - borderedInv A L N o (b, 0)‖ ≤ C * ‖b‖ ^ 2 ∧
          (∀ x ∈ closedBall (0 : (Abelian.AxialLink L N o → A) ×
              (LatticeLink (ι → ZMod N) ι → A)) r,
            IsBackgroundFieldEq A L N o τ b x → x = ξ b) ∧
          ∀ (y : ι → ZMod (L * N)) (β : LatticeLink (ι → ZMod N) ι → A),
            ‖weightIn A L N o δ y (fderiv ℂ ξ b β)‖ ≤
              C * ‖weighted (coarseWeight L N δ y) β‖ := by
  obtain ⟨ε₀, r, C₀, hε₀, hr, hC₀, hmain⟩ := exists_uniform_backgroundField L ho ho' τ hτ hfaith
  obtain ⟨ε, C₁, δ, hε, hεε, hC₁, hδ, hw⟩ :=
    exists_norm_weightIn_sub_le L ho ho' τ hτ hfaith C₀ hε₀
  refine ⟨ε, r, max C₀ C₁, δ, hε, hr, le_max_of_le_left hC₀, hδ, fun N _ ↦ ?_⟩
  obtain ⟨ξ, hξan, hξ⟩ := hmain N
  have hsub : ball (0 : LatticeLink (ι → ZMod N) ι → A) ε ⊆ ball 0 ε₀ := ball_subset_ball hεε
  have hw' := hw N ξ fun b hb ↦ ⟨(hξ b (hsub hb)).1, (hξ b (hsub hb)).2.1⟩
  refine ⟨ξ, hξan.mono hsub, fun b hb ↦ ?_⟩
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hξ b (hsub hb)
  refine ⟨h₁, h₂.trans (by gcongr; exact le_max_left _ _),
    h₃.trans (by gcongr; exact le_max_left _ _), h₄, fun y β ↦ ?_⟩
  exact (norm_weightIn_fderiv_le y hC₁ (hξan.mono hsub) (fun b hb b' hb' ↦ hw' b hb b' hb' y)
    hb β).trans (by gcongr; exact le_max_right _ _)

end Decay

end LatticeGauge
