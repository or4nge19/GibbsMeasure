/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.DualSlabShift
public import GibbsMeasure.Mathlib.MeasureTheory.Function.L2Kernel.TransferTwoSpace

/-!
# CLASS-SHIFT, the operator: a slab whose upper level is presented by another class

[LP1] (`QED3/OLD/Submanuscripts/…(LP1)/LPM1.tex`, upstream e9825ce) `prop:unequal-slabs`, proof
L4297–4299: the slab operator depends on the levels, not on how a chain presents them. In a class
system `ofs : O → ℤ` with a class bijection `κ` and shifts `u c` with `ofs (κ c) = ofs c + h (u c)`
(each class `c` is the class `κ c` read at the base point moved by `u c`), the slab of step `v`
from the class `c` to the class `b` and the slab of step `v' = v - u b` from `c` to `κ b` have
conjugate dual slab operators,

`𝔖_{c → b}[v] = U 𝔖_{c → κ b}[v'] W`, `U`, `W` unitary

(`exists_dualSlabOp_classShift_eq_comp_comp`: `U = M_s V` the translation of the upper mirror
variables by the shifts (`dualMirrorShift`) and of the Fock states (`chainModeShift`) with the mode
signs (`modeCongrSign`), from the entries `dualSlabEntry_shift` and the block transport
`MeasureTheory.transferOp_sigmaKernel_eq_comp_comp_of_sigmaCongr`, no integrability hypothesis),
hence equal Schatten norms at every exponent (`schattenNorm_dualSlabOp_classShift`).

Witness (`schattenNorm_dualSlabOp_classShift_diagMinus`): along `ℓ₋` in the class system
`twoClassOfs ε` with the swap of the two classes, the slab of step `v' + ε e₁` from the class `0`
to the class `0` (the exceptional slab of `C(n)` in the first fold of `prop:fold-any-side`,
L4496–4503, odd height `h + s` when `ε = 1`) has the Schatten norms of the slab of step `v'` from
the class `0` to the class `1` (the slab of `D'(k₁(h + s), n, n)`).

## References

* [LP1] *Reflection positivity for chamber QED on the infinite lattice* (`LPM1.tex` of the paper
  host), §4.2 `eq:slab-operator`, `eq:slab-operator-rules`; archived `QED3/OLD/` §10.
-/

@[expose] public section

open MeasureTheory Finset Matrix CubicalCochain CubicalCell AffineSignedPerm ExteriorAlgebra

namespace AbelianGauge

section ClassShift

variable {n : ℕ} {X : Type*} [AddCommGroup X] {h : X →+ ℤ} {m : Fin (n + 1) → ℤ}
  (p : (Fin (n + 1) → ℤ) →+ X) (hfin : ∀ t : ℤ, (h ⁻¹' {t}).Finite) (r : ℝ) [DecidableEq X]
  {Sp : Type*} [DecidableEq Sp] (γ : Fin (n + 1) → Matrix Sp Sp ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) [LinearOrder ((X × SignedPerm (Fin (n + 1))) × Sp)] [∀ k, Fintype (keySite h m Sp k)]
  {O : Type*} [DecidableEq O] (ofs : O → ℤ)

omit [DecidableEq X] [DecidableEq Sp] [∀ k, Fintype (keySite h m Sp k)] in
/-- The mode sign of a translation of the modes has modulus one. -/
theorem norm_modeCongrSign_chainModeShift {o o' : ℤ} {u : X}
    (ho : o' = o + h u) (K : Finset (chainMode h m Sp o ×ₗ Fin 2)) :
    ‖((modeCongrSign ℂ (chainModeShift h m Sp ho) K : ℤ) : ℂ)‖ = 1 := by
  rcases Int.units_eq_one_or (modeCongrSign ℂ (chainModeShift h m Sp ho) K) with e | e <;>
    simp [e]

variable [Finite O] [MeasurableSpace (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))]
  {κ : O ≃ O} {u : O → X} (hu : ∀ c, ofs (κ c) = ofs c + h (u c))

include hu in
/-- **CLASS-SHIFT, the operator** ([LP1] `prop:unequal-slabs`, proof L4297–4299): for a class
bijection `κ` with shifts `u` (`ofs (κ c) = ofs c + h (u c)`), the dual slab operator of the slab
of step `v` from the class `c` to the class `b` is `U 𝔖 W` with `U`, `W` unitary, `𝔖` the dual
slab operator of the slab of step `v' = v - u b` from `c` to `κ b`, for upper crossing weights
and diagonal matrices of the upper Fock states carried along by the translation of the modes
(`dualSlabEntry_shift`: `1`, the closing parity), a split `θ` invariant under `u b` and every
Grassmann insertion `G` of the open slab; no integrability hypothesis
(`MeasureTheory.transferOp_sigmaKernel_eq_comp_comp_of_sigmaCongr`). -/
theorem exists_dualSlabOp_classShift_eq_comp_comp {c b : O} {H : ℤ} (v v' : X)
    (hv : v = v' + u b) (hH : H = h v + ofs b) (hH' : H = h v' + ofs (κ b)) (hgap : ofs c < H)
    [Fintype (chainBlockSite h m Sp (ofs c) H)] (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (β : chainMode h m Sp (ofs c) ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp (ofs b) ×ₗ Fin 2 → ℂ)
    (α' : chainMode h m Sp (ofs (κ b)) ×ₗ Fin 2 → ℂ)
    (hα : ∀ q, α' (modeCongr (chainModeShift h m Sp (hu b)) q) = α q)
    (ε : chainMode h m Sp (ofs b) ×ₗ Fin 2 → ℂ) (ε' : chainMode h m Sp (ofs (κ b)) ×ₗ Fin 2 → ℂ)
    (hε : ∀ q, ε' (modeCongr (chainModeShift h m Sp (hu b)) q) = ε q)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) (hθ : ∀ c, θ (cellTranslate (u b) c) = θ c)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ)) :
    ∃ U ∈ unitary (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))))),
    ∃ W ∈ unitary (Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2)))) →L[ℂ]
      Lp ℂ 2 ((Measure.sigma (dualMirrorMeasure p hfin r ofs)).prod
        (Measure.count : Measure (Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2))))),
      dualSlabOp h m p hfin r γ w ρ M ofs c b v hH hgap τ β α (fockWeight ε) θ G =
        U ∘L dualSlabOp h m p hfin r γ w ρ M ofs c (κ b) v' hH' hgap τ β α' (fockWeight ε') θ G
          ∘L W := by
  have hrel : ∀ (z : DualMirrorVar p hfin ofs c)
      (y : InteriorCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H)
      (z' : DualMirrorVar p hfin ofs b) K K'',
      (Matrix.of fun I I' ↦ dualSlabEntry h m p hfin r γ w ρ M v hH hgap τ β α (fockWeight ε) θ G
        z y z' I I') K K'' =
      (Matrix.of fun I I' ↦ dualSlabEntry h m p hfin r γ w ρ M v' hH' hgap τ β α' (fockWeight ε')
        θ G z y (dualMirrorShift p hfin ofs ofs (hu b) z') I I') K
          (Equiv.finsetCongr (modeCongr (chainModeShift h m Sp (hu b))) K'') *
        ((modeCongrSign ℂ (chainModeShift h m Sp (hu b)) K'' : ℤ) : ℂ) := fun z y z' K K'' ↦ by
    simp only [Matrix.of_apply, Equiv.finsetCongr_apply]
    rw [dualSlabEntry_shift p hfin r γ w ρ M v v' hv hH hH' (hu b) hgap τ β α α' hα ε ε' hε θ hθ
      G z y z' K K'', dualMirrorShift_apply]
    ring
  exact exists_transferOp_eq_comp_comp_of_relabel
    (ν := interiorMeasure (fun i ↦ p (Pi.single i 1)) hfin 0 1 (boxReal r 0)
      (Measure.count : Measure ℤ) (ofs c) H)
    (sigmaRelabelEquiv κ (fun o ↦ dualMirrorShift p hfin ofs ofs (hu o))
      (fun o ↦ Equiv.finsetCongr (modeCongr (chainModeShift h m Sp (hu o)))))
    (MeasurableEquiv.refl _)
    (measurePreserving_sigmaRelabelEquiv κ _
      (fun o ↦ measurePreserving_dualMirrorShift p hfin r ofs ofs (hu o)) _)
    (MeasurePreserving.id _)
    (fun q ↦ ((modeCongrSign ℂ (chainModeShift h m Sp (hu q.2.1)) q.2.2 : ℤ) : ℂ)) (fun _ ↦ 1)
    ((measurable_of_countable fun I : Σ c : O, Finset (chainMode h m Sp (ofs c) ×ₗ Fin 2) ↦
      ((modeCongrSign ℂ (chainModeShift h m Sp (hu I.1)) I.2 : ℤ) : ℂ)).comp measurable_snd)
    (fun q ↦ norm_modeCongrSign_chainModeShift (hu q.2.1) q.2.2) measurable_const
    (fun _ ↦ norm_one) fun x y x' I' I ↦
      (sigmaKernel_eq_mul_of_sigmaCongr κ (fun o ↦ dualMirrorShift p hfin ofs ofs (hu o))
        (fun o ↦ Equiv.finsetCongr (modeCongr (chainModeShift h m Sp (hu o))))
        (fun o K ↦ ((modeCongrSign ℂ (chainModeShift h m Sp (hu o)) K : ℤ) : ℂ))
        (a := c) (b := b) hrel x y x' I' I).trans (mul_one _).symm

include hu in
/-- **CLASS-SHIFT, Schatten norms**: under the hypotheses of
`exists_dualSlabOp_classShift_eq_comp_comp`, the slab of step `v` from `c` to `b` and the slab of
step `v - u b` from `c` to `κ b` have the same Schatten norms at every exponent
(`ContinuousLinearMap.schattenNorm_comp_comp_of_mem_unitary`). -/
theorem schattenNorm_dualSlabOp_classShift {c b : O} {H : ℤ} (v v' : X)
    (hv : v = v' + u b) (hH : H = h v + ofs b) (hH' : H = h v' + ofs (κ b)) (hgap : ofs c < H)
    [Fintype (chainBlockSite h m Sp (ofs c) H)] (τ : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (β : chainMode h m Sp (ofs c) ×ₗ Fin 2 → ℂ) (α : chainMode h m Sp (ofs b) ×ₗ Fin 2 → ℂ)
    (α' : chainMode h m Sp (ofs (κ b)) ×ₗ Fin 2 → ℂ)
    (hα : ∀ q, α' (modeCongr (chainModeShift h m Sp (hu b)) q) = α q)
    (ε : chainMode h m Sp (ofs b) ×ₗ Fin 2 → ℂ) (ε' : chainMode h m Sp (ofs (κ b)) ×ₗ Fin 2 → ℂ)
    (hε : ∀ q, ε' (modeCongr (chainModeShift h m Sp (hu b)) q) = ε q)
    (θ : CubicalCell X (Fin (n + 1)) (1 + 1) → ℝ) (hθ : ∀ c, θ (cellTranslate (u b) c) = θ c)
    (G : SlabCellVar (fun i ↦ p (Pi.single i 1)) hfin 0 ℝ ℤ 1 (ofs c) H →
      ExteriorAlgebra ℂ (chainBlockSite h m Sp (ofs c) H ×ₗ Fin 2 → ℂ)) (e : ℝ) :
    (dualSlabOp h m p hfin r γ w ρ M ofs c b v hH hgap τ β α (fockWeight ε) θ G).schattenNorm e =
      (dualSlabOp h m p hfin r γ w ρ M ofs c (κ b) v' hH' hgap τ β α' (fockWeight ε') θ
        G).schattenNorm e := by
  obtain ⟨U, hU, W, hW, eq⟩ := exists_dualSlabOp_classShift_eq_comp_comp p hfin r γ w ρ M ofs hu
    v v' hv hH hH' hgap τ β α α' hα ε ε' hε θ hθ G
  rw [eq]
  exact ContinuousLinearMap.schattenNorm_comp_comp_of_mem_unitary hU hW _ e

end ClassShift

/-! ### The witness along `ℓ₋`: the exceptional slab of the first fold -/

section Witness

variable {S : AddSubgroup (Fin 3 → ℤ)} (hS : ∀ v ∈ S, diagMinusNormal ⬝ᵥ v = 0)

/-- **The swap of the two classes of `twoClassOfs ε` is a class shift along `ℓ₋`**: the class `0`
is the class `1` read at the base point moved by `ε e₁`, and the class `1` is the class `0` read
at the base point moved by `-ε e₁` (`twoClassOfs_one_eq_add_planeHeight`). -/
theorem twoClassOfs_swap_eq_add (ε : ℤ) (c : Fin 2) :
    twoClassOfs ε (Equiv.swap 0 1 c) = twoClassOfs ε c +
      planeHeight hS (![ε • planeCylinderHom S (Pi.single 0 1),
        -(ε • planeCylinderHom S (Pi.single 0 1))] c) := by
  have h1 := twoClassOfs_one_eq_add_planeHeight hS ε
  fin_cases c
  · simpa using h1
  · change twoClassOfs ε 0 = twoClassOfs ε 1 +
      planeHeight hS (-(ε • planeCylinderHom S (Pi.single 0 1)))
    rw [map_neg, h1]
    ring

variable (hfin : ∀ t : ℤ, (planeHeight hS ⁻¹' {t}).Finite) [DecidableEq (PlaneCylinder S)] (r : ℝ)
  {Sp : Type*} [DecidableEq Sp] (γ : Fin 3 → Matrix Sp Sp ℂ) (w : Fin 4 → ℝ) (ρ M : ℝ)
  [LinearOrder ((PlaneCylinder S × SignedPerm (Fin 3)) × Sp)]
  [∀ k, Fintype (keySite (planeHeight hS) diagMinusNormal Sp k)] (ε : ℤ)
  [MeasurableSpace (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε c) ×ₗ Fin 2))]
  [MeasurableSingletonClass (Σ c : Fin 2,
    Finset (chainMode (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε c) ×ₗ Fin 2))]

/-- **CLASS-SHIFT at the exceptional slab of the first fold** ([LP1] `prop:fold-any-side`
L4496–4503; `prop:unequal-slabs`, proof L4297–4299): in the class system `twoClassOfs ε` along
`ℓ₋`, the slab of step `v' + ε e₁` from the class `0` to the class `0` (the exceptional slab of the
one-step chain of `C(n)`, all levels in the class `0`; odd height `h + s` when `ε = 1`) and the
slab of step `v'` from the class `0` to the class `1` (the slab of `D'(k₁(h + s), n, n)`, offsets
`0`, `ε`) have the same Schatten norms at every exponent, for every Grassmann insertion `G`, the
split `1/4` and the upper weights carried along by the translation of the modes by `ε e₁`
(`schattenNorm_dualSlabOp_classShift` with the swap of the classes, `twoClassOfs_swap_eq_add`). -/
theorem schattenNorm_dualSlabOp_classShift_diagMinus {H : ℤ} (v' : PlaneCylinder S)
    (hH : H = planeHeight hS (v' + ε • planeCylinderHom S (Pi.single 0 1)) + twoClassOfs ε 0)
    (hH' : H = planeHeight hS v' + twoClassOfs ε 1) (hgap : twoClassOfs ε 0 < H)
    [Fintype (chainBlockSite (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 0) H)]
    (τ : CubicalCell (PlaneCylinder S) (Fin 3) 1 → Circle)
    (β : chainMode (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 0) ×ₗ Fin 2 → ℂ)
    (α' : chainMode (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 1) ×ₗ Fin 2 → ℂ)
    (G : SlabCellVar (fun i ↦ planeCylinderHom S (Pi.single i 1)) hfin 0 ℝ ℤ 1
        (twoClassOfs ε 0) H →
      ExteriorAlgebra ℂ (chainBlockSite (planeHeight hS) diagMinusNormal Sp (twoClassOfs ε 0) H ×ₗ
        Fin 2 → ℂ)) (e : ℝ) :
    (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r γ w ρ M (twoClassOfs ε)
        0 0 (v' + ε • planeCylinderHom S (Pi.single 0 1)) hH hgap τ β
        (α' ∘ modeCongr (chainModeShift _ _ Sp (twoClassOfs_swap_eq_add hS ε 0)))
        (fockWeight fun _ ↦ 1) (fun _ ↦ 1 / 4) G).schattenNorm e =
      (dualSlabOp (planeHeight hS) diagMinusNormal (planeCylinderHom S) hfin r γ w ρ M
        (twoClassOfs ε) 0 1 v' hH' hgap τ β α' (fockWeight fun _ ↦ 1) (fun _ ↦ 1 / 4)
        G).schattenNorm e :=
  schattenNorm_dualSlabOp_classShift (planeCylinderHom S) hfin r γ w ρ M (twoClassOfs ε)
    (κ := Equiv.swap 0 1) (twoClassOfs_swap_eq_add hS ε) (c := 0) (b := 0)
    (v' + ε • planeCylinderHom S (Pi.single 0 1)) v' rfl hH hH' hgap τ β _ α' (fun _ ↦ rfl)
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ rfl) (fun _ ↦ 1 / 4) (fun _ ↦ rfl) G e

end Witness

end AbelianGauge
