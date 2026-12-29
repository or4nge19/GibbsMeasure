/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.CoordinateReflection
public import GibbsMeasure.Model.AbelianGauge.CoverInsertion
public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.InsertionKernelSign

/-!
# Spatial reflection of covering potentials

The oriented cochain pullback transports the two spatial link potentials and
the temporal potential of a covering insertion. The same reflected links
transport the temporal gradient, including its orientation sign.
-/

@[expose] public section

open AffineSignedPerm CubicalCell CubicalCochain ExteriorAlgebra

namespace AbelianGauge

variable {n : ℕ}

/-- A spatial mirror preserves the orientation of every temporal link. -/
theorem pullback_mirrorReflection_temporal (μ : Fin n) (c t : ℤ)
    (A : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) (y : Fin n → ℤ) :
    let g := mirrorReflection (Pi.single μ.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let h := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
    pullback (fun x ↦ g • x) (Equiv.refl _) (fun i ↦ if i = μ.succ then -1 else 1)
        (fun i ↦ Pi.single i 1) 1 A (linkEquiv (Fin.cons t y, 0)) =
      A (linkEquiv (Fin.cons t (h • y), 0)) := by
  intro g h
  dsimp only [g, h]
  rw [pullback_mirrorReflection_single_linkEquiv]
  simp only [Ne.symm (Fin.succ_ne_zero μ), ite_false, one_mul, sub_zero]
  rw [mirrorReflection_single_smul_cons]

/-- Spatial potentials acquire the orientation sign and the reflected link base point. -/
theorem pullback_mirrorReflection_spatial (μ : Fin n) (c t : ℤ)
    (A : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) (y : Fin n → ℤ) (i : Fin n) :
    let g := mirrorReflection (Pi.single μ.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let h := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
    pullback (fun x ↦ g • x) (Equiv.refl _) (fun i ↦ if i = μ.succ then -1 else 1)
        (fun i ↦ Pi.single i 1) 1 A (linkEquiv (Fin.cons t y, i.succ)) =
      (if i = μ then -1 else 1 : ℝ) *
        A (linkEquiv (Fin.cons t (h • y - if i = μ then Pi.single μ 1 else 0), i.succ)) := by
  intro g h
  dsimp only [g, h]
  rw [pullback_mirrorReflection_single_linkEquiv, mirrorReflection_single_smul_cons]
  by_cases hi : i = μ
  · subst i
    simp only [ite_true]
    have hc : Fin.cons (α := fun _ : Fin (n + 1) ↦ ℤ) t
          (mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c • y) -
          Pi.single μ.succ 1 =
        Fin.cons t
          (mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c • y -
            Pi.single μ 1) := by
      ext j
      refine Fin.cases ?_ (fun k ↦ ?_) j <;> simp [Pi.single_apply]
    rw [hc]
  · simp [hi]

/-- Reflection transports the temporal gradient on every finite family of oriented links. -/
theorem linkGradient_mirrorReflection {S : Type*} (μ : Fin n) (c : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (a : (Fin n → ℤ) → ℝ) :
    let h := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
    let L' := fun σ ↦ (h • (L σ).1 - (if (L σ).2 = μ then Pi.single μ 1 else 0), (L σ).2)
    linkGradient L (fun y ↦ a (h • y)) =
      fun σ ↦ (if (L σ).2 = μ then -1 else 1 : ℝ) * linkGradient L' a σ := by
  intro h L'
  ext σ
  simp only [linkGradient, AddMonoidHom.coe_mk, ZeroHom.coe_mk, L']
  have hstep : h • ((L σ).1 + Pi.single (L σ).2 1) =
      h • (L σ).1 + (if (L σ).2 = μ then -Pi.single μ 1 else Pi.single (L σ).2 1) := by
    ext i
    simp only [h, mirrorReflection_single_smul_apply, Pi.add_apply, Pi.single_apply]
    split_ifs <;> simp_all
    ring
  rw [hstep]
  by_cases hi : (L σ).2 = μ
  · simp [hi, sub_eq_add_neg]
  · simp [hi]

variable {s J S : Type*} [Fintype s] [Fintype J] [Fintype S]
  [LinearOrder (J × Fin 2 × s)]

/-- Pulling back the bosonic argument reflects both link sets and crossing sites,
with the orientation action on the original finite kernel coordinates. -/
theorem coverLatticeInsKernel_pullback_mirrorReflection
    (μ : Fin n) (c : ℤ) (x : J → (Fin (n + 1) → ℤ) × SignedPerm (Fin (n + 1)))
    (b : J → Fin (n + 2)) (V : Matrix s s ℂ) (ε : s → ℤˣ)
    (w : Fin (n + 2) → ℝ) (ρ q : ℝ) (t₀ : ℤ)
    (L : S → (Fin n → ℤ) × Fin n) (yJ : J → Fin n → ℤ)
    (k : (S → ℝ) → (S → ℝ) → Matrix (Finset (J × Fin 2 × s))
      (Finset (J × Fin 2 × s)) ℂ)
    (Â : CubicalCell (Fin (n + 1) → ℤ) (Fin (n + 1)) 1 → ℝ) :
    let g := mirrorReflection (Pi.single μ.succ 1) (by simp [dotProduct, Pi.single_apply]) c
    let h := mirrorReflection (Pi.single μ 1) (by simp [dotProduct, Pi.single_apply]) c
    let η : S → ℤˣ := fun σ ↦ if (L σ).2 = μ then -1 else 1
    let L' := fun σ ↦ (h • (L σ).1 - (if (L σ).2 = μ then Pi.single μ 1 else 0), (L σ).2)
    coverLatticeInsKernel x b V ε w ρ q t₀ L yJ k
        (pullback (fun z ↦ g • z) (Equiv.refl _)
          (fun i ↦ if i = μ.succ then -1 else 1) (fun i ↦ Pi.single i 1) 1 Â) =
      coverLatticeInsKernel x b V ε w ρ q t₀ L' (fun j ↦ h • yJ j)
        (fun A B ↦ k (η • A) (η • B)) Â := by
  intro g h η L'
  let pb := CubicalCochain.pullback (fun z ↦ g • z) (Equiv.refl _)
    (fun i ↦ if i = μ.succ then -1 else 1) (fun i ↦ Pi.single i 1) 1 Â
  let a : (Fin n → ℤ) → ℝ := fun y ↦ Â (linkEquiv (Fin.cons t₀ y, 0))
  let aθ := fun y ↦ a (h • y)
  let A₁ : S → ℝ := fun σ ↦
    Â (linkEquiv (Fin.cons (t₀ + 1) (L' σ).1, (L' σ).2.succ))
  let A₀ : S → ℝ := fun σ ↦ Â (linkEquiv (Fin.cons t₀ (L' σ).1, (L' σ).2.succ))
  have hspatial (t : ℤ) : (fun σ ↦ pb (linkEquiv (Fin.cons t (L σ).1, (L σ).2.succ))) =
      η • (fun σ ↦ Â (linkEquiv (Fin.cons t (L' σ).1, (L' σ).2.succ))) := by
    ext σ
    dsimp only [pb]
    rw [pullback_mirrorReflection_spatial]
    by_cases hi : (L σ).2 = μ <;> simp [η, L', h, hi, Units.smul_def]
  have htemporal : (fun y ↦ pb (linkEquiv (Fin.cons t₀ y, 0))) = aθ :=
    funext fun y ↦ pullback_mirrorReflection_temporal μ c t₀ Â y
  have hd : linkGradient L aθ = η • linkGradient L' a := by
    rw [linkGradient_mirrorReflection]
    ext σ
    by_cases hi : (L σ).2 = μ <;> simp [η, L', h, hi, Units.smul_def]
  have hφ : modePhase (s := s) q (siteEval yJ) aθ =
      modePhase q (siteEval (fun j ↦ h • yJ j)) a := rfl
  have hs := ExteriorAlgebra.insKernel_sign
    (Pi.basisFun ℂ ((J × Fin 2 × s) ⊕ₗ (J × Fin 2 × s)))
    ExteriorAlgebra.modeSwap η (ExteriorAlgebra.modeWeight (fun j ↦ w (b j)) ρ ε)
    (modePhase q (siteEval yJ)) (modePhase q (siteEval (fun j ↦ h • yJ j)))
    (linkGradient L) (linkGradient L') k A₁ A₀ aθ a hd hφ
  unfold coverLatticeInsKernel
  rw [hspatial, hspatial, htemporal]
  exact congrArg (ExteriorAlgebra.map
    (modeEmb
      (loMode V ε (fun j α ↦ Finsupp.single (toLex ((x j, α), 0)) 1)
        (fun j α ↦ Finsupp.single (toLex ((x j, α), 1)) 1))
      (upMode V
        (fun j α ↦ Finsupp.single
          (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 0)) 1)
        (fun j α ↦ Finsupp.single
          (toLex ((chamberNeighbor (AddMonoidHom.id _) (x j) (b j), α), 1)) 1)))) hs

end AbelianGauge
