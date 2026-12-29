/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.Finsupp.PairReflection
public import GibbsMeasure.Model.AbelianGauge.CoverInsertionTranslate
public import GibbsMeasure.Model.ChamberDirac.FreeResponse
public import GibbsMeasure.Mathlib.GroupTheory.SignedPerm.CoordinateReflection
/-!
# Reflection of covering fields and their finite quotients

The reflection on the native finitely supported covering fields is exactly the
existing Grassmann reflection after passing to a finite quotient. Quotienting
commutes with reflection whenever the site maps intertwine; injectivity is unnecessary.

The concrete Pauli corollaries use the original doubled matrices
`γ_μ = diag(σ_μ, -σ_μ)` of `QED3/QED3.tex` (31a47c5):742–746.
They prove involution at every coordinate mirror, and anticommutation for every
pair of distinct coordinate directions and every pair of mirror offsets.
-/

@[expose] public section
noncomputable section

open Matrix ExteriorAlgebra AffineSignedPerm CubicalCochain

namespace AffineSignedPerm
variable {n : ℕ} {X s : Type*} [Fintype X] [DecidableEq X] [Fintype s] [DecidableEq s]

/-- The sparse reflection is the existing finite-field Grassmann reflection. -/
theorem lcoeFun_pairReflection
    (θ : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1)))
    (J : Matrix s s ℂ) (v : ((X × SignedPerm (Fin (n + 1))) × s) ×ₗ Fin 2 →₀ ℂ) :
    (Finsupp.lcoeFun (R := ℂ)) (Finsupp.pairReflection θ J v) =
      grassmannReflection θ J ((Finsupp.lcoeFun (R := ℂ)) v) := by
  have hs0 (a : (X × SignedPerm (Fin (n + 1))) × s) :
      (Finsupp.lcoeFun (R := ℂ))
        (Finsupp.single (toLex (a, (0 : Fin 2))) 1) = fieldPsi a := by
    ext z
    by_cases hz : z = toLex (a, 0) <;> simp [Finsupp.lcoeFun_apply, fieldPsi, hz]
  have hs1 (a : (X × SignedPerm (Fin (n + 1))) × s) :
      (Finsupp.lcoeFun (R := ℂ))
        (Finsupp.single (toLex (a, (1 : Fin 2))) 1) = fieldPsiBar a := by
    ext z
    by_cases hz : z = toLex (a, 1) <;> simp [Finsupp.lcoeFun_apply, fieldPsiBar, hz]
  have key (a : X × SignedPerm (Fin (n + 1))) (α : s) (b : Fin 2) :
      (Finsupp.lcoeFun (R := ℂ))
        (Finsupp.pairReflection θ J (Finsupp.single (toLex ((a, α), b)) 1)) =
      grassmannReflection θ J
        ((Finsupp.lcoeFun (R := ℂ)) (Finsupp.single (toLex ((a, α), b)) 1)) := by
    fin_cases b
    · change (Finsupp.lcoeFun (R := ℂ))
        (Finsupp.pairReflection θ J (Finsupp.single (toLex ((a, α), 0)) 1)) =
        grassmannReflection θ J ((Finsupp.lcoeFun (R := ℂ)) (Finsupp.single (toLex ((a, α), 0)) 1))
      rw [Finsupp.pairReflection_single_zero, hs0, grassmannReflection_fieldPsi]
      simp only [map_neg, map_sum, map_smul, hs1]
    · change (Finsupp.lcoeFun (R := ℂ))
        (Finsupp.pairReflection θ J (Finsupp.single (toLex ((a, α), 1)) 1)) =
        grassmannReflection θ J ((Finsupp.lcoeFun (R := ℂ)) (Finsupp.single (toLex ((a, α), 1)) 1))
      rw [Finsupp.pairReflection_single_one, hs1, grassmannReflection_fieldPsiBar]
      simp only [map_neg, map_sum, map_smul, hs0]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single g c =>
    have hc : Finsupp.single g c = c • Finsupp.single g 1 := by simp
    rw [hc]
    simp only [map_smulₛₗ]
    obtain ⟨⟨⟨a, α⟩, b⟩, rfl⟩ := toLex.surjective g
    exact congrArg (star c • ·) (key a α b)

end AffineSignedPerm

namespace AbelianGauge
variable {n : ℕ} {X s : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X]
  [Fintype s] [DecidableEq s]

/-- Reflection of covering fields descends exactly through an intertwining finite quotient. -/
theorem coverQuot_reflection (p : (Fin (n + 1) → ℤ) →+ X)
    {θ : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)) →
      (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1))}
    {θ' : X × SignedPerm (Fin (n + 1)) → X × SignedPerm (Fin (n + 1))}
    (hθ : ∀ a, (p (θ a).1, (θ a).2) = θ' (p a.1, a.2)) (J : Matrix s s ℂ)
    (u : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
    coverQuot p (reflection (Finsupp.pairReflection θ J) u) =
      reflection (grassmannReflection θ' J) (coverQuot p u) := by
  let L := (Finsupp.linearEquivFunOnFinite ℂ ℂ _).toLinearMap ∘ₗ
    Finsupp.lmapDomain ℂ ℂ (fun g : CoverGen n s ↦
      toLex (((p (ofLex g).1.1.1, (ofLex g).1.1.2), (ofLex g).1.2), (ofLex g).2))
  have hgen (v : CoverGen n s →₀ ℂ) :
      L (Finsupp.pairReflection θ J v) = grassmannReflection θ' J (L v) := by
    have h := Finsupp.lmapDomain_pairReflection
      (fun a : (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)) ↦ (p a.1, a.2)) hθ J v
    change Finsupp.lcoeFun (R := ℂ) _ = grassmannReflection θ' J (Finsupp.lcoeFun (R := ℂ) _)
    rw [h]
    exact lcoeFun_pairReflection θ' J _
  have hm (z : ExteriorAlgebra ℂ (CoverGen n s →₀ ℂ)) :
      coverQuot p (mapSemilinear (Finsupp.pairReflection θ J) z) =
        mapSemilinear (grassmannReflection θ' J) (coverQuot p z) := by
    induction z using ExteriorAlgebra.induction with
    | algebraMap c => simp
    | ι v =>
      simp only [mapSemilinear_ι, coverQuot, map_apply_ι]
      exact congrArg (ExteriorAlgebra.ι ℂ) (hgen v)
    | add a b ha hb => simp only [map_add, ha, hb]
    | mul a b ha hb => simp only [map_mul, ha, hb]
  simpa only [reflection, coverQuot, map_reverse] using
    congrArg CliffordAlgebra.reverse (hm u)


/-- The source doubled-Pauli reflection of covering fields is involutive at every
coordinate mirror, including both site and link planes. -/
theorem pairReflection_pauli_mirror_involutive (μ : Fin 3) (c : ℤ) :
    let g := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
    Function.Involutive (Finsupp.pairReflection
      (fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • a.1, g.right * a.2))
      (fromBlocks (pauli μ) 0 0 (-pauli μ))) := by
  let g := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
  have hg : g * g = 1 := mirrorReflection_mul_self _ c
  have hgr : g.right * g.right = 1 :=
    congrArg (fun z : AffineSignedPerm (Fin 3) ↦ z.right) hg
  dsimp only
  refine Finsupp.pairReflection_involutive ?_ (isHermitian_fromBlocks_pauli μ).eq ?_
  · intro a
    change (g • (g • a.1), g.right * (g.right * a.2)) = a
    apply Prod.ext
    · rw [← mul_smul, hg, one_smul]
    · rw [← mul_assoc, hgr, one_mul]
  · rw [fromBlocks_multiply]
    simp [pauli_mul_self, fromBlocks_one]

/-- Source doubled-Pauli reflections in distinct coordinate directions anticommute
on the original covering fields, at arbitrary mirror offsets. -/
theorem pairReflection_pauli_mirror_anticommute {μ ν : Fin 3} (hμν : μ ≠ ν)
    (c d : ℤ) (v : CoverGen 2 (Fin 2 ⊕ Fin 2) →₀ ℂ) :
    let g := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
    let h := mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) d
    Finsupp.pairReflection
        (fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • a.1, g.right * a.2))
        (fromBlocks (pauli μ) 0 0 (-pauli μ))
        (Finsupp.pairReflection
          (fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (h • a.1, h.right * a.2))
          (fromBlocks (pauli ν) 0 0 (-pauli ν)) v) =
      -Finsupp.pairReflection
        (fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (h • a.1, h.right * a.2))
        (fromBlocks (pauli ν) 0 0 (-pauli ν))
        (Finsupp.pairReflection
          (fun a : (Fin 3 → ℤ) × SignedPerm (Fin 3) ↦ (g • a.1, g.right * a.2))
          (fromBlocks (pauli μ) 0 0 (-pauli μ)) v) := by
  let g := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
  let h := mirrorReflection (Pi.single ν 1) (by simp [dotProduct, Pi.single_apply]) d
  have hgh : g * h = h * g := mirrorReflection_single_comm hμν c d
  have hgr : g.right * h.right = h.right * g.right :=
    congrArg (fun z : AffineSignedPerm (Fin 3) ↦ z.right) hgh
  dsimp only
  refine Finsupp.pairReflection_anticommute ?_
    (isHermitian_fromBlocks_pauli μ).eq (isHermitian_fromBlocks_pauli ν).eq ?_ v
  · intro a
    change (g • (h • a.1), g.right * (h.right * a.2)) =
      (h • (g • a.1), h.right * (g.right * a.2))
    apply Prod.ext
    · rw [← mul_smul, ← mul_smul, hgh]
    · rw [← mul_assoc, ← mul_assoc, hgr]
  · have hc := fromBlocks_neg_anticomm pauli_mul_add_pauli_mul μ ν
    rw [ite_eq_right hμν] at hc
    exact eq_neg_of_add_eq_zero_left hc

end AbelianGauge
