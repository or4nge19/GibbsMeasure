/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Analysis.CStarAlgebra.Matrix.IntrinsicLog

/-!
# The intrinsic logarithm of `SU(n)` as a function

`Matrix.intrinsicLog g`: the intrinsic logarithm of `G = SU(n)`
(`theorem_0_complete_account_raw_I.tex` at 5d883a6, L823–826), the inverse of `Y ↦ exp (i Y)` on
the intrinsic-logarithm domain (`Matrix.intrinsicLogDomain`), read on matrices. On the image of
the domain it is a preimage in the domain (`Matrix.intrinsicLog_mem_and_exp`). For `n = 2`:
* `Matrix.mem_image_intrinsicLogDomain_fin_two_iff`: a unitary `2 × 2` matrix lies in the image iff
  it is special unitary and not `-1` (`Matrix.specialUnitaryGroup.bijOn_expUnitary_fin_two`);
* `Matrix.intrinsicLog_eq_argSelfAdjoint_fin_two`: there `Y ↦ exp (i Y)` is injective on the
  domain and the intrinsic logarithm is the principal argument `Unitary.argSelfAdjoint`.
The injectivity for every `n` ([CA] I:L823) is `Matrix.injOn_intrinsicLogDomain` (in
`…/IntrinsicLog/Injective`), so for every `n` the function is THE inverse on the domain
(`Matrix.intrinsicLog_exp_of_mem`).
-/

@[expose] public section

open Complex Set
open scoped Matrix.Norms.L2Operator

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The intrinsic logarithm of `SU(n)`** ([CA] I:L823–826): the inverse of `Y ↦ exp (i Y)` on
the intrinsic-logarithm domain, read on matrices: at a matrix `exp (i Y)` with `Y` in the domain,
a preimage in the domain (`intrinsicLog_mem_and_exp`), the only one (`intrinsicLog_exp_of_mem`,
every `n`); the principal argument for `n = 2` (`intrinsicLog_eq_argSelfAdjoint_fin_two`). No
statement reads it off the image. -/
noncomputable def intrinsicLog (g : Matrix n n ℂ) : selfAdjoint (Matrix n n ℂ) :=
  Function.invFunOn (fun Y : selfAdjoint (Matrix n n ℂ) ↦ NormedSpace.exp (I • (Y : Matrix n n ℂ)))
    (intrinsicLogDomain n) g

/-- **On the image of the domain the intrinsic logarithm is a logarithm in the domain.** -/
theorem intrinsicLog_mem_and_exp {g : Matrix n n ℂ}
    (hg : g ∈ (fun Y : selfAdjoint (Matrix n n ℂ) ↦ NormedSpace.exp (I • (Y : Matrix n n ℂ))) ''
      intrinsicLogDomain n) :
    intrinsicLog g ∈ intrinsicLogDomain n ∧
      NormedSpace.exp (I • (intrinsicLog g : Matrix n n ℂ)) = g :=
  Function.invFunOn_pos hg

/-- **The image of the intrinsic-logarithm domain of `SU(2)`**: a unitary `2 × 2` matrix is
`exp (i Y)` for some `Y` in the domain iff it is special unitary and not `-1`
(`specialUnitaryGroup.bijOn_expUnitary_fin_two`). -/
theorem mem_image_intrinsicLogDomain_fin_two_iff {u : unitary (Matrix (Fin 2) (Fin 2) ℂ)} :
    (u : Matrix (Fin 2) (Fin 2) ℂ) ∈ (fun Y : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ↦
        NormedSpace.exp (I • (Y : Matrix (Fin 2) (Fin 2) ℂ))) '' intrinsicLogDomain (Fin 2) ↔
      (u : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ ∧
        (u : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1 := by
  constructor
  · rintro ⟨Y, hY, hYu⟩
    change NormedSpace.exp (I • (Y : Matrix (Fin 2) (Fin 2) ℂ)) = u at hYu
    have h := specialUnitaryGroup.expUnitary_mem_fin_two hY
    rwa [selfAdjoint.expUnitary_coe, hYu] at h
  · rintro ⟨hu, h1⟩
    refine ⟨Unitary.argSelfAdjoint u,
      specialUnitaryGroup.argSelfAdjoint_mem_intrinsicLogDomain_fin_two hu h1, ?_⟩
    have h := congrArg Subtype.val (expUnitary_argSelfAdjoint
      (specialUnitaryGroup.norm_sub_one_lt_two_fin_two hu h1))
    rwa [selfAdjoint.expUnitary_coe] at h

/-- **The intrinsic logarithm of `SU(2)` is the principal argument** on `SU(2) ∖ {-1}`: there
`Y ↦ exp (i Y)` is injective on the domain (`specialUnitaryGroup.invOn_argSelfAdjoint_fin_two`),
and the principal argument is the preimage. -/
theorem intrinsicLog_eq_argSelfAdjoint_fin_two {u : unitary (Matrix (Fin 2) (Fin 2) ℂ)}
    (hu : (u : Matrix (Fin 2) (Fin 2) ℂ) ∈ specialUnitaryGroup (Fin 2) ℂ)
    (h1 : (u : Matrix (Fin 2) (Fin 2) ℂ) ≠ -1) :
    intrinsicLog (u : Matrix (Fin 2) (Fin 2) ℂ) = Unitary.argSelfAdjoint u := by
  set f := fun Y : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ) ↦
    NormedSpace.exp (I • (Y : Matrix (Fin 2) (Fin 2) ℂ))
  have hf (Y : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)) :
      f Y = (selfAdjoint.expUnitary Y : Matrix (Fin 2) (Fin 2) ℂ) :=
    (selfAdjoint.expUnitary_coe Y).symm
  have hinj : InjOn f (intrinsicLogDomain (Fin 2)) := by
    intro Y hY Y' hY' h
    have h' : selfAdjoint.expUnitary Y = selfAdjoint.expUnitary Y' :=
      Subtype.ext (by rw [← hf, ← hf]; exact h)
    have hinv := specialUnitaryGroup.invOn_argSelfAdjoint_fin_two.1
    exact (hinv hY).symm.trans ((congrArg Unitary.argSelfAdjoint h').trans (hinv hY'))
  have hmem := specialUnitaryGroup.argSelfAdjoint_mem_intrinsicLogDomain_fin_two hu h1
  have hfu : f (Unitary.argSelfAdjoint u) = u := by
    rw [hf, expUnitary_argSelfAdjoint
      (specialUnitaryGroup.norm_sub_one_lt_two_fin_two hu h1)]
  rw [← hfu]
  exact hinj.leftInvOn_invFunOn hmem

end Matrix
