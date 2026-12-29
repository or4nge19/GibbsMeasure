/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.CoverInsertion
public import GibbsMeasure.Model.AbelianGauge.AdmissibleTranslate

/-!
# Translation of covering kernel insertions

The translation action on the covering Grassmann algebra transports the constructed
`coverLatticeInsKernel` exactly: its time, links, crossing sites and mode sites move,
while its labelled kernel is unchanged. This is the translation part of the transport
at `QED3/QED3.tex` (31a47c5):3074–3081, before quotienting or integration.
-/

@[expose] public section

noncomputable section

open ExteriorAlgebra AffineSignedPerm CubicalCell

namespace AbelianGauge

variable {n : ℕ} {s J S : Type*} [Fintype s] [Fintype J] [Fintype S]
  [LinearOrder (J × Fin 2 × s)]

/-- Translating a covering insertion translates all of its geometric data and
preserves the same kernel on its original labelled link and mode spaces. -/
theorem obsTranslate_coverLatticeInsKernel (v : Fin (n + 1) → ℤ)
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : Matrix s s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s))
      (Finset (J × Fin 2 × s)) ℂ) :
    obsTranslate v (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k) =
      coverLatticeInsKernel (fun j ↦ ((x j).1 + v, (x j).2)) b V ε w ρ q
        (t₀ + v 0) (fun σ ↦ ((L σ).1 + Fin.tail v, (L σ).2))
        (fun j ↦ yJ j + Fin.tail v) k := by
  have hcons (t : ℤ) (y : Fin n → ℤ) :
      Fin.cons t y + v = Fin.cons (t + v 0) (y + Fin.tail v) := by
    ext μ
    refine Fin.cases ?_ (fun ν ↦ ?_) μ <;> rfl
  have hneighbor (j : J) :
      chamberNeighbor (AddMonoidHom.id _) ((x j).1 + v, (x j).2) (b j) =
        ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j)).1 + v,
          (chamberNeighbor (AddMonoidHom.id _) (x j) (b j)).2) := by
    simp [chamberNeighbor, chamberAct, add_right_comm]
  have hlink (t : ℤ) (y : Fin n → ℤ) (μ : Fin (n + 1)) :
      (⟨(linkEquiv (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) t y, μ)).site + v,
          (linkEquiv (Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) t y, μ)).dirs⟩ :
        CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1) =
      linkEquiv (Fin.cons (t + v 0) (y + Fin.tail v), μ) :=
    CubicalCell.ext (hcons t y) rfl
  funext A
  simp only [obsTranslate_apply, coverLatticeInsKernel, coverShift,
    map_crossingInsKernel]
  simp only [map_loMode, map_upMode]
  simp only [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
    coverGenShift, Equiv.trans_apply, Equiv.prodCongr_apply,
    ofLex_toLex, Prod.map_apply, Equiv.refl_apply, siteShift_apply, hneighbor]
  simp only [hlink, add_right_comm t₀ 1 (v 0)]
  have hd : linkGradient L
      (fun y ↦ A (linkEquiv (Fin.cons (t₀ + v 0) (y + Fin.tail v), 0))) =
      linkGradient (fun σ ↦ ((L σ).1 + Fin.tail v, (L σ).2))
        (fun y ↦ A (linkEquiv (Fin.cons (t₀ + v 0) y, 0))) := by
    ext σ
    simp only [linkGradient, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [add_right_comm (L σ).1 (Pi.single (L σ).2 1) (Fin.tail v)]
  have hφ : modePhase (s := s) q (siteEval yJ)
      (fun y ↦ A (linkEquiv (Fin.cons (t₀ + v 0) (y + Fin.tail v), 0))) =
      modePhase q (siteEval (fun j ↦ yJ j + Fin.tail v))
        (fun y ↦ A (linkEquiv (Fin.cons (t₀ + v 0) y, 0))) := rfl
  simp only [crossingInsKernel, insKernel, hd, hφ]

variable {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X] [DecidableEq s]

/-- Every translate of the constructed insertion has the corresponding translated
finite-generator insertion as its quotient reading. No admissibility premise on
the constructed observable, or injectivity premise on its support, is needed. -/
theorem quotRead_obsTranslate_coverLatticeInsKernel
    (p : (Fin (n + 1) → ℤ) →+ X) (r : ℝ) (v : Fin (n + 1) → ℤ)
    (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : Matrix s s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s))
      (Finset (J × Fin 2 × s)) ℂ)
    (c : Configuration (fun μ ↦ p (Pi.single μ 1)) r 1) :
    quotRead p r (obsTranslate v (coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k)) c =
      liftRead p (latticeInsKernel p (fun j ↦ (p ((x j).1 + v), (x j).2))
        b V ε w ρ q (t₀ + v 0) (fun σ ↦ ((L σ).1 + Fin.tail v, (L σ).2))
        (fun j ↦ yJ j + Fin.tail v) k) c := by
  rw [obsTranslate_coverLatticeInsKernel]
  exact quotRead_coverLatticeInsKernel p r _ b V ε w ρ q _ _ _ k c

end AbelianGauge
