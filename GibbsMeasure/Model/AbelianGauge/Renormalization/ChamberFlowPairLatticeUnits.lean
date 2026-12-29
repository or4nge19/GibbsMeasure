/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairPhotonAdmission
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBackgroundGauge
public import GibbsMeasure.Model.AbelianGauge.Renormalization.TerminalPrintedUnitsMass

/-!
# The photon field at the stop in lattice units

QED3.tex 31a47c5 l.14864–14870 ("Both `A + c_θ` and `A^g + c_θ` lie in `Dom_k` by
prop:photon-domain-preservation") with the printed units of the terminal field (l.13851–13854,
`B^{[j]}(b) = L^{j/2} B(L^j b)`; l.14038–14043, `L^{-k/2} c_θ = H_θ`): the carrier's photon domain
measures the field itself against the thresholds `t_i(e) = e^{-3/4 + iε}` (l.6210–6224), so a
field `A` of the lattice units with `‖dA‖_∞ ≤ c P`, `c = c_k = L^{k/2}`, is admitted through the
rescaled field `c⁻¹ A` of the print: the pair `(H_k^ph(A - ∇λ + c_θ), 0)` lies in the image
`c · dom` of the stop's connection domain under the print's threshold `P ≤ p_*` (l.6245 at
`p_*`), at every charge `q` in `c_θ = θ/(q N)`.

* `inv_smul_chamberPhotonField_sub_gradient_add`: `c⁻¹ (H_k(A - ∇φ + θ/(qN)), 0)` is
  `(H_k(c⁻¹ A - ∇(c⁻¹ φ) + θ/(c q N)), 0)`.
* `exists_chargeCeiling_inv_smul_chamberPhotonField_mem_connectionDomain_of_flow`: the photon
  field at the stop of the flow in lattice units lies in `c · dom`.

## References

* QED3.tex (31a47c5): l.6210–6224, l.6245, l.6255–6257, l.13851–13854, l.14038–14043,
  l.14864–14870.
-/

@[expose] public section

open Finset LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open Extraction

/-- **The photon pair of a rescaled field** (QED3.tex 31a47c5 l.14038–14043): for every real `c`,
`c⁻¹ (H_k^ph(A - ∇φ + θ/(q N)), 0) = (H_k^ph(c⁻¹ A - ∇(c⁻¹ φ) + θ/(c q N)), 0)`; the constant
`θ/(q N)` of the lattice units is the constant `θ/(c q N)` of the rescaled field. -/
theorem inv_smul_chamberPhotonField_sub_gradient_add (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]
    (c : ℝ) (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) (φ : (Fin 3 → ZMod N) → ℝ) (q : ℝ)
    (θ : Fin 3 → ℝ) :
    (c : ℂ)⁻¹ • (chamberPhotonField L k N (rfl : L ^ k * N = L ^ k * N)
        (A - gradient (Pi.single · 1) φ + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦
          θ l.dir / (q * N)), (0 : LatticeLink (Fin 3 → ZMod (L ^ k * N)) (Fin 3) → ℂ)) =
      (chamberPhotonField L k N rfl (c⁻¹ • A - gradient (Pi.single · 1) (c⁻¹ • φ) +
        fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (c * q * N)), 0) := by
  have h : c⁻¹ • (A - gradient (Pi.single · 1) φ + fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦
      θ l.dir / (q * N)) = c⁻¹ • A - gradient (Pi.single · 1) (c⁻¹ • φ) +
      fun l : LatticeLink (Fin 3 → ZMod N) (Fin 3) ↦ θ l.dir / (c * q * N) := by
    rw [smul_add, smul_sub, map_smul]
    congr 1
    funext l
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [Prod.smul_mk, smul_zero, ← Complex.ofReal_inv, ← chamberPhotonField_smul, h]

/-- WEAKER than the print, said first: as
`exists_chargeCeiling_chamberPhotonField_sub_gradient_mem_connectionDomain_of_flow` (the carrier's
photon constants in `C_B`; the hypotheses of prop:rgfl-scales in the carrier's form and odd
`L ≥ 13`; one existential ceiling `ē` asked of `e_{k_*}`); the domain is the image `c · dom` of
the stop's connection domain, not `dom`: at `dom` itself the field of curvature `c P` needs
`8 C_B c P ≤ t_3(e_{k_*})`, which l.6245 does not give. GENERALISATION: every `c > 0`, every
potential map `λ`, every `q` and `θ`.

**hζ at the stop of the flow in lattice units** (QED3.tex 31a47c5 l.14864–14870, l.14231–14233;
the admission clause l.6255–6257 under l.6245 at `p_*`; the units l.13851–13854,
l.14038–14043): below the ceiling of the stop form, for the stop level `j + 1 = k_*`, every
threshold `0 ≤ P ≤ v̂_{K-k_*}^p = p_*`, every scale `c > 0` (the consumer's `c = c_k = L^{k/2}`),
every potential map `λ`, charge `q` (the consumer's `q = e_0`) and `θ`, every real `A` with
`|curl A| ≤ c P` and mean zero has `c⁻¹ (H_{k_*}^ph (A - ∇λ + θ/(q N)), 0)` in the connection
domain of the stop level (thresholds `t_i(e_{k_*})`, `e_{k_*}^{-1+2ε}`, `e_{k_*}^{-1+3ε}`, cube
side `L^m`, radius `L L^m`); that is, the pair lies in `{ζ | c⁻¹ ζ ∈ dom}`.
ORDER OF THE BINDERS: as the stop form, with the scale `c` after the threshold `P`. -/
theorem exists_chargeCeiling_inv_smul_chamberPhotonField_mem_connectionDomain_of_flow
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L)
    {κb : Type*} [Fintype κb] (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (m : ℕ) (p : ℝ) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 200) :
    ∃ ē : ℝ, 0 < ē ∧ ∀ (r T K : ℕ) (vK : ℝ), 0 < vK →
      (∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L) → (31 * L + 16 : ℝ) < vK ^ r →
      depthSizeIndex L m r T vK 0 ≤ 0 → stopDepth L m r T vK < K →
      Real.exp (-depthLogCharge L vK (K - stopLevel L m r T K vK)) ≤ ē →
      ∀ j : ℕ, j + 1 = stopLevel L m r T K vK →
      ∀ P : ℝ, 0 ≤ P → P ≤ depthLogCharge L vK (K - (j + 1)) ^ p →
      ∀ c : ℝ, 0 < c →
      ∀ (lam : (LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
          (Fin 3) → ℝ) → (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1)))) → ℝ)
        (q : ℝ) (θ : Fin 3 → ℝ),
      ∀ A ∈ terminalSmall (Fin 3) (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (c * P),
        dirMean A = 0 →
        (c : ℂ)⁻¹ • (chamberPhotonField L (j + 1) (L * (L ^ m * chamberFlowSide L m T K (j + 1)))
            rfl (A - gradient (Pi.single · 1) (lam A) +
              fun l : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K (j + 1))))
                  (Fin 3) ↦
                θ l.dir / (q * (L * (L ^ m * chamberFlowSide L m T K (j + 1)) : ℕ))),
            (0 : LatticeLink (Fin 3 → ZMod (L ^ (j + 1) *
              (L * (L ^ m * chamberFlowSide L m T K (j + 1))))) (Fin 3) → ℂ)) ∈
          connectionDomain (ι := Fin 3) (L ^ (j + 1))
            (L * (L ^ m * chamberFlowSide L m T K (j + 1))) (L ^ m)
            ((L : ℝ) * ((L ^ m : ℕ) : ℝ)) α
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 1)
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 2)
            (connectionThreshold (Real.exp (-depthLogCharge L vK (K - (j + 1)))) ε 3)
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 2 * ε))
            (Real.exp (-depthLogCharge L vK (K - (j + 1))) ^ (-1 + 3 * ε)) := by
  obtain ⟨ē, hē, H⟩ :=
    exists_chargeCeiling_chamberPhotonField_sub_gradient_mem_connectionDomain_of_flow hα0 hα1 L
      hL hL13 bE m p hε0 hε
  refine ⟨ē, hē, fun r T K vK hvK hscale h31 hT hK hē' j hj P hP0 hPle c hc lam q θ A hA hmean ↦
    ?_⟩
  rw [inv_smul_chamberPhotonField_sub_gradient_add L (j + 1) _ c A (lam A) q θ]
  exact H r T K vK hvK hscale h31 hT hK hē' j hj P hP0 hPle (fun _ ↦ c⁻¹ • lam A) (c * q) θ
    (c⁻¹ • A) ((inv_smul_mem_terminalSmall_iff hc P A).2 hA)
    (by rw [dirMean_smul, hmean, smul_zero])

end AbelianGauge
