/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFlowPairPhotonAdmission

/-!
# Curl-free fields belong to the photon domain

The zero-curvature case of QED3.tex prop:photon-domain-preservation, l.6255–6257,
puts every flat real connection in `Dom_k`, at every positive charge. The local photon
representative has all three bounds zero, so no charge smallness is needed. In particular
this admits the constant field of QED3_supplement.tex l.4985–4996.
-/

@[expose] public section

open LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge

open Extraction

/-- Every curl-free real connection belongs to the photon domain. The geometry is that of
`isLocallyGaugeRegular_lineLandauMinimizer_photonLocalConst`; the three local bounds vanish,
so every positive charge and every exponent `ε` are allowed. -/
theorem mem_chamberPhotonDomain_of_curl_eq_zero {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (L : ℕ) [NeZero L] (hL : Odd L) {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (k N M : ℕ) [NeZero N] (hM : 0 < M)
    (hN : 13 * ((2 * L + 1) * M) ≤ 3 * N) {e : ℝ} (he : 0 < e) (ε : ℝ)
    (A : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (hA : Abelian.curl (Pi.single · 1) A = 0) :
    A ∈ chamberPhotonDomain L k N (L ^ k) rfl M e ε α := by
  obtain ⟨C, γ, hC4, hγ, hγ1, h0, h1, h2, -⟩ :=
    exists_photonConstants_isLocallyRegular_weakenedBasisFluctuation hα0 hα1 L hL bE
  have hC : 0 ≤ C := (by positivity : (0 : ℝ) ≤ 4 * Real.exp 2).trans hC4
  have hn : Odd (L ^ k) := hL.pow
  have hreg := isLocallyGaugeRegular_lineLandauMinimizer_photonLocalConst hC hγ hγ1 hn
    (h0 (L ^ k) N hn) (h1 (L ^ k) N hn) (h2 (L ^ k) N hn) hM hN A
    (le_refl (0 : ℝ)) (fun Q ↦ by rw [hA]; simp)
  have hfield : chamberPhotonField L k N (rfl : L ^ k * N = L ^ k * N) A =
      fun l ↦ ((lineLandauMinimizer (L ^ k) N 1 A l : ℝ) : ℂ) := by
    funext l
    simp only [chamberPhotonField]
    rw [lineLandauMinimizer_eq_linkTransport (L := L) (N := N) k A,
      linkTransport_linkTransport]
    rfl
  change chamberPhotonField L k N rfl A ∈ gaugeDomain (ι := Fin 3) (L ^ k) N M
    ((L : ℝ) * M) α (connectionThreshold e ε 1 / 4) (connectionThreshold e ε 2 / 4)
    (connectionThreshold e ε 3 / 4)
  rw [hfield]
  simp only [mul_zero] at hreg
  exact mem_gaugeDomain_of_lt hreg
    (div_pos (connectionThreshold_pos he 1) (by norm_num))
    (div_pos (connectionThreshold_pos he 2) (by norm_num))
    (div_pos (connectionThreshold_pos he 3) (by norm_num))

/-- Curl-free fields are admitted at every level up to the flow's stop. The scale hypotheses
supply the local geometry; there is no additional charge ceiling or mass hypothesis. -/
theorem mem_chamberPhotonDomain_of_curl_eq_zero_of_flow {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL13 : 13 ≤ L)
    {κb : Type*} [Fintype κb]
    (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L))
    (m r T K : ℕ) {vK : ℝ} (hvK : 0 < vK)
    (hscale : ∀ v ≥ vK, (1 + 3 * Real.log L / (2 * v)) ^ r < L)
    (h31 : (31 * L + 16 : ℝ) < vK ^ r) (hT : depthSizeIndex L m r T vK 0 ≤ 0)
    (hK : stopDepth L m r T vK < K) (k : ℕ) (hk : k ≤ stopLevel L m r T K vK)
    (ε : ℝ) (A : LatticeLink (Fin 3 → ZMod (L * (L ^ m * chamberFlowSide L m T K k)))
      (Fin 3) → ℝ) (hA : Abelian.curl (Pi.single · 1) A = 0) :
    A ∈ chamberPhotonDomain L k (L * (L ^ m * chamberFlowSide L m T K k)) (L ^ k) rfl
      (L ^ m) (Real.exp (-depthLogCharge L vK (K - k))) ε α := by
  have h13 := ((chamberFlowSide_data_of_stopDepth_lt hL13 hL hvK hscale h31 hT hK).2.2.2 k hk).2
  exact mem_chamberPhotonDomain_of_curl_eq_zero hα0 hα1 L hL bE k _ (L ^ m)
    (pow_pos (NeZero.pos L) m)
    (thirteen_mul_le_of_mul_eq (by omega) h13 (mul_assoc _ _ _)) (Real.exp_pos _) ε A hA

end AbelianGauge
