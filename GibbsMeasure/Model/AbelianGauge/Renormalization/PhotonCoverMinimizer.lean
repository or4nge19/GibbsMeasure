/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.PhotonCoverConsistency
public import GibbsMeasure.Model.LatticeGauge.Abelian.LineLandauCover

/-!
# The photon reconstruction of the cover is the pullback of that of the smaller torus

QED3.tex 31a47c5 eq:photon-exact-cover-consistency (l.6349–6355) at `O = H_k^ph`, proved at
l.6360–6363, at the data of the projected system: the coarse torus of side `J N` covers that of
side `N` by `siteProj J N` (`photonPullback J N` on coarse photon fields), and the reconstruction
`H_k^ph = lineLandauMinimizer L · k` of the cover at a pulled-back coarse field is the pullback of
the reconstruction of the smaller torus along the reduction `(ℤ/L^k J N)^ι → (ℤ/L^k N)^ι` of the
fine tori. This is the `H_k^ph` entry of the photon operators that prop:rgcov-projected-system
uses at l.12948–12949.

* `OddCover.lineLandauMinimizer_photonPullback`.

## References

* QED3.tex 31a47c5: l.4300–4366, l.6335–6363, l.12922–12949.
-/

@[expose] public section

open LatticeGauge LatticeGauge.Abelian

namespace AbelianGauge.OddCover

variable {ι : Type*} [Fintype ι] [LinearOrder ι] (J N : ℕ) [NeZero J] [NeZero N]

/-- **The photon reconstruction commutes with the pullback of the odd cover** (QED3.tex 31a47c5
eq:photon-exact-cover-consistency l.6349–6355 at `O = H_k^ph`, l.6360–6363): for the coarse
pullback `photonPullback J N` of the cover of side `J N`, `H_k^ph (pj^* B)` is `H_k^ph B` read
through the reduction of the fine tori. WEAKER THAN THE PRINT: `H_k^ph` only (not `Δ_k`, `C`,
`Δ̃_k`, the resolvents, `C_k^{1/2}`, `Sq_k`, the axial minimiser of l.6356–6358, nor the weakened
families `H_k^ph(s')`); the fine pullback is the reduction `torusReduce` of the fine tori, whose
sides `L^k (J N)` and `J (L^k N)` are equal but not syntactically. STRONGER: every `J`, odd or
not. -/
theorem lineLandauMinimizer_photonPullback (L : ℕ) [NeZero L] (k : ℕ)
    (B : LatticeLink (ι → ZMod N) ι → ℝ) :
    lineLandauMinimizer L (J * N) k (photonPullback J N B) =
      fun l ↦ lineLandauMinimizer L N k B
        ⟨torusReduce ι (towerSize_dvd_towerSize (Dvd.intro_left J rfl) k) l.site, l.dir⟩ := by
  have e : photonPullback J N B =
      fun c ↦ B ⟨torusReduce ι (Dvd.intro_left J rfl) c.site, c.dir⟩ := by
    funext l
    rfl
  rw [e]
  exact lineLandauMinimizer_comp_torusReduce (Dvd.intro_left J rfl) k B

end AbelianGauge.OddCover
