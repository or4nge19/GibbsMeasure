/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.TunedPair

/-!
# The lattice mass of the tuned pair at the cutoff level

QED3.tex 31a47c5 eq:rgfl-physical-scales (l.13335–13341: `η = L^{-N}`, `K = N + log_L h`,
`μ_j = m̄ a_j`, `a_j = L^{j-N}`), `P_N(e)` (l.13738–13747) and the total lattice mass
`μ_N = m̄η + m_{0,N}(e)` (thm:rgfl-common-pair, l.13770). The chamber matrix of the continuum
cutoff has the diagonal parameter `M = μ_N + (ρ/2) ∑ w` and the charge `q = e √η`
(eq:reg-lattice-mass l.766–769, l.972–977, l.4230–4234). The common partition comparison is
stated with the reference mass `μ̂_K` (`depthMass`), one counterterm `m_c` and the charge
`e^{-v̂_K}` for both tori ("the two tori use the same real mass", l.15104–15105). With `m_c` the
mass of the pair tuned on the TOP torus (`P_N(e)`: `v_K = -log(e √h)`, `T = n + i_0`,
`K = N + log_L h ≥ 3`) these are `m̄η`, `m_{0,N}(e)` and `e √η`, and the comparison's diagonal
parameter `(μ̂_K + (ρ/2) ∑ w) + m_c` is `μ_N + (ρ/2) ∑ w` on both tori. NOT stated here: the
terminal mass at each stop, which is that of the top pair's trajectory (thm:rgfl-common-pair,
l.13749–13763): `0` at the top stop, and at the reference stop the top trajectory's mass `m_*`, in
general not `0` (eq:rgfl-reference-terminal-input, l.13806–13811).

* `AbelianGauge.depthMass_eq_bareMass`: `μ̂_K = m̄ L^{-N}` at `K = N + log_L h`.
* `AbelianGauge.chamberTunedPair_of_three_le`: above the threshold the named pair is the tuned
  pair of the flow on the top torus.
* `AbelianGauge.depthMass_add_chamberTunedFlowPair_fst_eq_totalLatticeMass`: the identification.

## References

* QED3.tex 31a47c5: l.766–769, l.972–977, l.4230–4234, l.13335–13341, l.13386–13389,
  l.13738–13747, l.13762–13770.
-/

@[expose] public section

noncomputable section

open Finset ExteriorAlgebra LatticeGauge LatticeGauge.Abelian AffineSignedPerm EuclideanSpace

namespace AbelianGauge

open Extraction Polymer

/-- **The level-zero mass is the bare lattice mass** (eq:rgfl-physical-scales, QED3.tex 31a47c5
l.13335–13341 at `j = 0`: `μ_0 = m̄ a_0 = m̄ η`, `η = L^{-N}`): for `0 < m̄ ≤ 1`,
`h = L^{⌊log_L m̄⁻¹⌋}` and the cutoff level `K = N + log_L h`, the running mass
`μ̂_K = m̄ h L^{-K}` is `m̄ L^{-N}`. -/
theorem depthMass_eq_bareMass (L : ℕ) {mbar : ℝ} (hm : 0 < mbar) (hm1 : mbar ≤ 1) (N : ℕ) :
    depthMass L mbar (N + (Int.log L mbar⁻¹).toNat) = mbar * (L : ℝ) ^ (-(N : ℤ)) := by
  have h0 : 0 ≤ Int.log L mbar⁻¹ := by
    rw [Int.log_of_one_le_right L (one_le_inv_iff₀.2 ⟨hm, hm1⟩)]
    exact Nat.cast_nonneg _
  have he : Int.log L mbar⁻¹ - ((N + (Int.log L mbar⁻¹).toNat : ℕ) : ℤ) = -(N : ℤ) := by
    rw [Nat.cast_add, Int.toNat_of_nonneg h0]
    ring
  rw [depthMass, he]

section Leaf

variable (ρ : ℝ) (L : ℕ) [NeZero L] (n r : ℕ) (ε α κ : ℝ) {κb : Type*} [Fintype κb]
  (bE : OrthonormalBasis κb ℝ (blockAxialKernel (Fin 3) L)) (mbar p0 : ℝ)
  [∀ a b : ℕ, LinearOrder (ActivityLeg a b (Fin 2 ⊕ Fin 2))]
  [∀ a b c : ℕ, LinearOrder (FirstLeg a b (Fin 2 ⊕ Fin 2) (Fin 3 → ZMod c))]
  [∀ c : ℕ, LinearOrder ((Fin 3 → ZMod c) × (Fin 2 ⊕ Fin 2))]
  [∀ c : ℕ, LinearOrder (ChamberSite c × (Fin 2 ⊕ Fin 2))]

/-- **Above the threshold the named pair is the tuned pair of the flow on the top torus**
(QED3.tex 31a47c5 l.13738–13747, `P_N(e)` for `N ≥ N_min`, `K = N + log_L h ≥ 3`): at
`v_K = -log(e √h)`, the top torus `T = n + i_0` and `K = N + log_L h`. -/
theorem chamberTunedPair_of_three_le (N : ℕ) (e : ℝ) (hN : 3 ≤ N + (Int.log L mbar⁻¹).toNat) :
    chamberTunedPair ρ L n r ε α κ bE mbar p0 N e =
      chamberTunedFlowPair L n
        (n + depthSizeExp L r (-Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ))) 0)
        (N + (Int.log L mbar⁻¹).toNat) (-Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)))
        ε α κ ρ bE mbar p0 r := by
  unfold chamberTunedPair
  exact ite_eq_left hN

/-- **The lattice mass and the charge of the common partition comparison at the named pair are
those of the cutoff law** (QED3.tex 31a47c5 eq:reg-lattice-mass l.766–769, l.972–977,
l.4230–4234; the total lattice mass `μ_N = m̄η + m_{0,N}(e)` of thm:rgfl-common-pair, l.13770;
`P_N(e)`, l.13738–13747): at the data `v_K = -log(e √h)`, `T = n + i_0`, `K = N + log_L h ≥ 3`
of `P_N(e)`, `0 < m̄ ≤ 1` and `e > 0`, the reference mass `m_f = μ̂_K` is `m̄η` (`η = L^{-N}`),
the counterterm `m_c` of the tuned pair of the flow on `T` is the first component `m_{0,N}(e)` of
the named pair, the diagonal parameter `(m_f + (ρ/2) ∑ w) + m_c` of the comparison's chamber
matrix is `(m̄η + m_{0,N}(e)) + (ρ/2) ∑ w`, and the charge `q = e^{-v̂_K}` is `e √η`. The cutoff
law of the continuum construction has the diagonal parameter `μ + (ρ/2) ∑ w` at the total lattice
mass `μ = m̄η + m_{0,N}(e)` and the charge `e √η` (l.972–977, l.4232–4233). -/
theorem depthMass_add_chamberTunedFlowPair_fst_eq_totalLatticeMass (w : Fin 4 → ℝ)
    (hm : 0 < mbar) (hm1 : mbar ≤ 1) (N : ℕ) {e : ℝ} (he : 0 < e)
    (hN : 3 ≤ N + (Int.log L mbar⁻¹).toNat) {T K : ℕ} {vK mf mc q : ℝ}
    (hvK : vK = -Real.log (e * √(L ^ (Int.log L mbar⁻¹).toNat : ℕ)))
    (hT : T = n + depthSizeExp L r vK 0) (hK : K = N + (Int.log L mbar⁻¹).toNat)
    (hmf : mf = depthMass L mbar K)
    (hmc : mc = (chamberTunedFlowPair L n T K vK ε α κ ρ bE mbar p0 r).1)
    (hq : q = Real.exp (-depthLogCharge L vK K)) :
    mf = mbar * (L : ℝ) ^ (-(N : ℤ)) ∧ mc = (chamberTunedPair ρ L n r ε α κ bE mbar p0 N e).1 ∧
      (mf + ρ / 2 * ∑ i, w i) + mc =
        (mbar * (L : ℝ) ^ (-(N : ℤ)) + (chamberTunedPair ρ L n r ε α κ bE mbar p0 N e).1) +
          ρ / 2 * ∑ i, w i ∧
      q = e * √((L : ℝ) ^ (-(N : ℤ))) := by
  subst hvK hT hK hmf hmc hq
  have h1 := depthMass_eq_bareMass L hm hm1 N
  rw [chamberTunedPair_of_three_le ρ L n r ε α κ bE mbar p0 N e hN]
  refine ⟨h1, rfl, ?_, exp_neg_depthLogCharge_eq_bareCharge N _ he⟩
  rw [h1]
  ring

end Leaf

end AbelianGauge
