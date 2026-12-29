/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.Abelian.LineWeakenedCover

/-!
# The periodic image of the weakened photon minimiser away from full strength

QED3.tex 31a47c5 sets the projected parameter families by pulling back the parameters,
`Õ(s) = O₂(p^* s)` (l.12953), takes the operator on the smaller torus to be their periodic image
(eq:rgcov-signed-image-kernel l.12963–12967), and identifies it with the smaller torus's own
operator at full strength (prop:rgcov-projected-system, l.12977–12978). For the weakened
straight-line minimiser `H(s)(b, b') = H(b, b') w(b, b'; s)` (eq:photon-weakened-definitions
l.6052–6061) this file gives the exact defect at every parameter:

* `weakenedLineMinimizer_sub_periodize_eq_sum`:
  `H₁(s)(b, b') - H̃(s)(b, b') = ∑_{t over b'} H₂(1)(σ b, t) (w₁(b, b'; s) - w₂(σ b, t; p^* s))`,
  the sum over all lifts `t` of the column `b'`, from the exact cover consistency
  (`periodize_weakenedLineMinimizer_one`).

The weights `w₂(σ b, t; p^* s)` use the paths from a cube centre to the lift `t` (l.6036–6039).
Neither their agreement with `w₁(b, b'; s)` at the nearest lift nor a non-zero term is shown here.
-/

@[expose] public section

open Finset Matrix

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {n N M K P K' : ℕ} [NeZero n] [NeZero N]
  [NeZero K] [NeZero P] [NeZero K']

/-- **The defect of the periodic image of the weakened minimiser** (QED3.tex 31a47c5 l.12953,
eq:rgcov-signed-image-kernel l.12963–12967 at the character `χ = 1`,
eq:photon-weakened-definitions l.6052–6061): on the cover `(ℤ/n P)^ι` of `(ℤ/n N)^ι`
(`N = M K ∣ P = M K'`, `K ∣ K'`), at every parameter `s` of the smaller torus and every section
`σ` of the reduction of the fine links, the smaller torus's weakened minimiser `H₁(s)` minus the
periodic image of the cover's `H₂(p^* s)` is, at `(b, b')`, the sum over the lifts `t` of `b'` of
the exact cover kernel `H₂(1)(σ b, t)` times the weight defect `w₁(b, b'; s) - w₂(σ b, t; p^* s)`.
At `s = 1` every weight is `1` and the defect vanishes (`periodize_weakenedLineMinimizer_one`).
WEAKER THAN THE PRINT: nothing (the print states no identity away from `s = 1`). -/
theorem weakenedLineMinimizer_sub_periodize_eq_sum (hN : M * K = N) (hP : M * K' = P)
    (h2 : 2 ≤ n * M) (hK2 : 2 ≤ K) (hK'2 : 2 ≤ K') (h : N ∣ P) (hK : K ∣ K')
    (σ : LatticeLink (ι → ZMod (n * N)) ι → LatticeLink (ι → ZMod (n * P)) ι)
    (hσ : ∀ l, (⟨torusReduce ι (mul_dvd_mul_left n h) (σ l).site, (σ l).dir⟩ :
      LatticeLink (ι → ZMod (n * N)) ι) = l)
    (s : (ι → ZMod K) → ℂ) (l : LatticeLink (ι → ZMod (n * N)) ι)
    (j : LatticeLink (ι → ZMod N) ι) :
    weakenedLineMinimizer n M K s l j -
        periodize σ (fun t : LatticeLink (ι → ZMod P) ι ↦
          (⟨torusReduce ι h t.site, t.dir⟩ : LatticeLink (ι → ZMod N) ι)) 1
          (weakenedLineMinimizer n M K' (fun x ↦ s (torusReduce ι hK x))) l j =
      ∑ t with (⟨torusReduce ι h t.site, t.dir⟩ : LatticeLink (ι → ZMod N) ι) = j,
        weakenedLineMinimizer n M K' 1 (σ l) t *
          (minimizerWeight n M K s l j -
            minimizerWeight n M K' (fun x ↦ s (torusReduce ι hK x)) (σ l) t) := by
  have e₁ : weakenedLineMinimizer n M K s l j =
      weakenedLineMinimizer n M K 1 l j * minimizerWeight n M K s l j := by
    rw [weakenedLineMinimizer_one hN h2 hK2]
    rfl
  have e₂ : ∀ t : LatticeLink (ι → ZMod P) ι,
      weakenedLineMinimizer n M K' (fun x ↦ s (torusReduce ι hK x)) (σ l) t =
        weakenedLineMinimizer n M K' 1 (σ l) t *
          minimizerWeight n M K' (fun x ↦ s (torusReduce ι hK x)) (σ l) t := fun t ↦ by
    rw [weakenedLineMinimizer_one hP h2 hK'2]
    rfl
  have e₀ : weakenedLineMinimizer n M K 1 l j =
      ∑ t with (⟨torusReduce ι h t.site, t.dir⟩ : LatticeLink (ι → ZMod N) ι) = j,
        weakenedLineMinimizer n M K' 1 (σ l) t := by
    have h₀ := congrFun (congrFun
      (periodize_weakenedLineMinimizer_one hN hP h2 hK2 hK'2 h σ hσ) l) j
    rw [periodize_apply] at h₀
    rw [← h₀]
    exact Finset.sum_congr rfl fun t _ ↦ by rw [Pi.one_apply, one_mul]
  rw [periodize_apply, e₁, e₀, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [Pi.one_apply, one_mul, e₂ t, mul_sub]

end LatticeGauge.Abelian
