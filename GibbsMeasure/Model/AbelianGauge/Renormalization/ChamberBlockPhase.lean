/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberBackgroundGauge

/-!
# The block phases, the outgoing phases and the polymer set of the step

The fermion data of the block transformation `T_k^x` (QED3.tex 31a47c5
eq:rg-step-block-transformation l.10666–10682) as named objects with closed formulas, at a
positive level `k`, on the level-`k` torus `(ℤ/T)³` of link variables (`q = e_k`):

* `chamberBlockPhase`: the one-step block phases `χ_B(z) = U_B(z', z) = e^{i e_k η_k (τB)(z', z)}`
  of the averaging operator `𝒜_k(B) = Q(B)` into the `L`-spaced lattice (l.10252–10258; the
  phases l.7640–7643, `Q(B) Q^T(-B) = 1` with the entries `L^{-3} U_B(z', z)` l.10280–10282): FBM1's
  coarse transports `coarseTransportMap` from the centre of the block of side `L^{k+1}` to the
  centre of the unit block `z`, as in the source data of C9's chain
  (`weakenedMeanField_expLinkC_sub_gradient`).
* **The phase recursion** `chamberSitePhase_succ`: the nested phase at depth `k + 1` is the nested
  phase at depth `k` times `χ_B` of the unit block (`𝒬_{k+1} = Q 𝒬_k`, l.10363–10367;
  `τ_{k+1} = τ_k + τ(z', z)`, `expPhaseC_nestedPhaseMap_succ_torusLift`).
* `chamberUnitGaugePhase`, `chamberOutgoingPhase`: the gauge `e^{i e_k ω}` at the centres of the
  unit blocks (the change of variables `Ψ ↦ e^{i e_k ω_k} Ψ` of the proof, l.10777–10779) and at
  the centres of the blocks of side `L^{k+1}` (the outgoing phases "evaluated at the `L`-spaced
  sites", l.10681–10682).
* **The sign of `ω`** (`chamberBlockPhase_sub_gradient`,
  `blockAverageUnits_chamberBlockPhase_sub_gradient`,
  `blockAverageUnits_inv_chamberBlockPhase_sub_gradient`): `χ_{B - dω} = χ_B u⁻¹ (ω_out ∘ π)`, so
  `𝒜_k(B - dω) diag(u) = diag(ω_out) 𝒜_k(B)` and `𝒜_k(-(B - dω)) diag(u⁻¹) = diag(ω_out⁻¹)
  𝒜_k(-B)`: the print's transport identity `U_{B-dω}(c, c') e^{ieω(c')} = e^{ieω(c)} U_B(c, c')`
  (l.10783–10787). With `𝓑_k = 𝒜 - dω_k` (`chamberBackgroundGauge`, the print's sign) the outgoing
  phases of `T_k^x` are `ω_z = e^{+i e_k ω_k(x_z)}` (l.10674–10677), as the carrier's
  `stepTransform` takes them (`L⁻¹ ω` on `Ψ'`, `L⁻¹ ω⁻¹` on `Ψ̄'`).
* The instances at the step data: `chamberStepBlockPhase` (`χ` at `B = 𝓑_k + 𝒞 + A_χ`, no `ζ`:
  the block Gaussian is at `𝒯`, l.10672–10678, l.10801–10808) and `chamberStepOutgoingPhase`
  (`ω_z` at `ω_k(A')`); `chamberStepBlockPhase_eq`, `blockAverageUnits_chamberStepBlockPhase`:
  after the change of variables the block average is that of the gauge-free `𝒯 + A_χ`, with the
  outgoing phases.
* `chamberPhotonDomain`: `Dom_k` (l.6221–6224), the real block fields with `H_k^ph A ∈ ¼ R̃_k`;
  witness `zero_mem_chamberPhotonDomain`.
* `connectedPolymers`: the polymer set `𝒫_k` (l.8551: the face-connected polymers of `M`-cubes,
  the index set `Λp` of C9's chain); `image_connectedPolymers`: reblocking maps `𝒫_k` ONTO
  `𝒫_{k+1}` (into: `connected_induce_image_torusCoarse`; onto: the cubes of the blocks of a polymer
  form a polymer, `exists_mem_connectedPolymers_image_eq`); `singleton_mem_connectedPolymers`:
  every single cube is a polymer.

## References

* QED3.tex 31a47c5: l.7625–7660 (the phases), l.8540–8555 (polymers), l.10236–10290 (the step
  operators), l.10660–10870 (the block transformation and the proof of the density identity).
-/

@[expose] public section

noncomputable section

open Finset Matrix LatticeGauge LatticeGauge.Abelian EuclideanSpace AffineSignedPerm SimpleGraph

namespace AbelianGauge

/-! ### The one-step block phases and the phase recursion -/

section BlockPhase

variable (L k N : ℕ) {T : ℕ}

/-- **The one-step block phases** `χ_B(z) = U_B(z', z) = e^{i e_k η_k (τB)(z', z)}` of the
averaging operator `𝒜_k(B) = Q(B)` of the step (QED3.tex 31a47c5 l.10252–10258, phases
l.7640–7643, entries `L^{-3} U_B(z', z)` l.10280–10282): for a link field `B` on the level-`k`
torus `(ℤ/T)³` (link variables, `q = e_k`) and a unit site `z ∈ (ℤ/L N)³`, `e^{i q τB(z', z)}`,
`τB(z', z)` the six-path average of `B` from the centre `z'` of the block of side `L^{k+1}` over
`z` to the centre of the unit block `z` (FBM1's `coarseTransportMap`). -/
def chamberBlockPhase (q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    (Fin 3 → ZMod (L * N)) → ℂˣ :=
  expPhaseC q (coarseTransportMap (ZMod.torusCast T) L k (L * N))
    (fun c ↦ B (LatticeLink.equivCubicalCell.symm c))

/-- **The phase recursion** (QED3.tex 31a47c5 l.10363–10367, `𝒬_{k+1}(B) = Q(B) 𝒬_k(B)`;
l.7640–7643, `τ_{k+1} = τ_k + τ(z', z)`): on the level-`k` torus `T = L^k (L N)`, the nested phase
of depth `k + 1` of a site is its nested phase of depth `k` times the one-step block phase of its
unit block. -/
theorem chamberSitePhase_succ [NeZero T] (hT : T = L ^ k * (L * N)) (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (x : Fin 3 → ZMod T) :
    chamberSitePhase L (k + 1) q B x = chamberSitePhase L k q B x *
      chamberBlockPhase L k N q B (torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) := by
  subst hT
  rw [siteCast_rfl]
  exact congrFun (expPhaseC_nestedPhaseMap_succ_torusLift (n := 2) L k (N₁ := L * N)
    (ZMod.torusCast (L ^ k * (L * N))) q fun b ↦ B (LatticeLink.equivCubicalCell.symm b)) (x, 1)

/-- **The phase recursion as functions**: `ψ_{k+1} = ψ_k · (χ_B ∘ block)`. -/
theorem chamberSitePhase_succ_eq [NeZero T] (hT : T = L ^ k * (L * N)) (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) :
    chamberSitePhase L (k + 1) q B = fun x ↦ chamberSitePhase L k q B x *
      chamberBlockPhase L k N q B (torusBlockIndex (L ^ k) (L * N) (siteCast hT x)) :=
  funext (chamberSitePhase_succ L k N hT q B)

end BlockPhase

/-! ### The gauge phases and the sign of `ω` -/

section GaugePhase

variable (L k N : ℕ) {T : ℕ}

/-- **The gauge at the unit sites** `u(z) = e^{i e_k ω(c_z)}` (QED3.tex 31a47c5 l.10777–10779, the
change of variables `Ψ ↦ e^{i e_k ω_k} Ψ` on the unit lattice): `c_z` the centre of the unit block
`z` on the level-`k` torus `(ℤ/T)³`. -/
def chamberUnitGaugePhase (q : ℝ) (ω : (Fin 3 → ZMod T) → ℝ) : (Fin 3 → ZMod (L * N)) → ℂˣ :=
  fun z ↦ Circle.toUnits (Circle.exp
    (q * ω (ZMod.torusCast T (blockCenter (L ^ k) (ZMod.torusLift z)))))

/-- **The outgoing phases** `ω_y = e^{i e_k ω(x_y)}` (QED3.tex 31a47c5 l.10674–10682: the gauge
function in the outgoing phases "is evaluated at the `L`-spaced sites"): `x_y` the centre of the
block of side `L^{k+1}` of `y ∈ (ℤ/N)³` on the level-`k` torus `(ℤ/T)³`, the reference fine site of
the `L`-block `y`. -/
def chamberOutgoingPhase (q : ℝ) (ω : (Fin 3 → ZMod T) → ℝ) : (Fin 3 → ZMod N) → ℂˣ :=
  fun y ↦ Circle.toUnits (Circle.exp
    (q * ω (ZMod.torusCast T (blockCenter (L ^ (k + 1)) (ZMod.torusLift y)))))

/-- **The block phases of a real gauge** (the transport identity
`U_{B-dω}(c, c') e^{ieω(c')} = e^{ieω(c)} U_B(c, c')`, QED3.tex 31a47c5 l.10783–10787, at the
coarse transports): `χ_{B - ∇ω}(z) = χ_B(z) u(z)⁻¹ ω_out(π z)`, `π = torusBlockIndex L N`. -/
theorem chamberBlockPhase_sub_gradient [NeZero L] [NeZero N] (q : ℝ)
    (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ) (ω : (Fin 3 → ZMod T) → ℝ) :
    chamberBlockPhase L k N q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) = fun z ↦
      chamberBlockPhase L k N q B z * (chamberUnitGaugePhase L k N q ω z)⁻¹ *
        chamberOutgoingPhase L k N q ω (torusBlockIndex L N z) := by
  have h := expPhaseC_coarseTransportMap_sub_gradient (ZMod.torusCast T) L k (L * N) q B ω
  simp only [ZMod.torusCast_single] at h
  funext z
  have hz := congrFun h z
  rw [blockIndex_torusLift_eq_torusLift_torusCoarse, Circle.exp_neg, Circle.exp_neg, map_inv,
    map_inv, inv_inv] at hz
  exact hz

/-- **The sign of `ω`: the average of a gauged connection** (QED3.tex 31a47c5 l.10777–10798):
`𝒜_k(B - dω) diag(u) = diag(ω_out) 𝒜_k(B)`, i.e. after `Ψ ↦ u Ψ` the average of the gauged
connection carries the outgoing phases `ω_out = e^{+i e_k ω}` at the `L`-spaced sites. -/
theorem blockAverageUnits_chamberBlockPhase_sub_gradient [NeZero L] [NeZero N] {s : Type*}
    [Fintype s] [DecidableEq s] (q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (ω : (Fin 3 → ZMod T) → ℝ) :
    blockAverageUnits (s := s) (torusBlockIndex L N)
        (chamberBlockPhase L k N q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ))) *
        diagonal (fun a : (Fin 3 → ZMod (L * N)) × s ↦
          (chamberUnitGaugePhase L k N q ω a.1 : ℂ)) =
      diagonal (fun a : (Fin 3 → ZMod N) × s ↦ (chamberOutgoingPhase L k N q ω a.1 : ℂ)) *
        blockAverageUnits (s := s) (torusBlockIndex L N) (chamberBlockPhase L k N q B) := by
  rw [chamberBlockPhase_sub_gradient]
  ext a b
  rw [mul_diagonal, diagonal_mul, blockAverageUnits_apply, blockAverageUnits_apply]
  split_ifs with h
  · rw [← h.1]
    simp only [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  · simp

/-- **The barred average of a gauged connection**: `𝒜_k(-(B - dω)) diag(u⁻¹) = diag(ω_out⁻¹)
𝒜_k(-B)` (the inverse phases, QED3.tex 31a47c5 l.10793–10794: "The barred identity has the inverse
phase"). -/
theorem blockAverageUnits_inv_chamberBlockPhase_sub_gradient [NeZero L] [NeZero N] {s : Type*}
    [Fintype s] [DecidableEq s] (q : ℝ) (B : LatticeLink (Fin 3 → ZMod T) (Fin 3) → ℂ)
    (ω : (Fin 3 → ZMod T) → ℝ) :
    blockAverageUnits (s := s) (torusBlockIndex L N)
        (fun z ↦ (chamberBlockPhase L k N q (B - fun l ↦ (gradient (Pi.single · 1) ω l : ℂ)) z)⁻¹) *
        diagonal (fun a : (Fin 3 → ZMod (L * N)) × s ↦
          (((chamberUnitGaugePhase L k N q ω a.1)⁻¹ : ℂˣ) : ℂ)) =
      diagonal (fun a : (Fin 3 → ZMod N) × s ↦
          (((chamberOutgoingPhase L k N q ω a.1)⁻¹ : ℂˣ) : ℂ)) *
        blockAverageUnits (s := s) (torusBlockIndex L N)
          (fun z ↦ (chamberBlockPhase L k N q B z)⁻¹) := by
  rw [chamberBlockPhase_sub_gradient]
  ext a b
  rw [mul_diagonal, diagonal_mul, blockAverageUnits_apply, blockAverageUnits_apply]
  split_ifs with h
  · rw [← h.1]
    simp only [_root_.mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  · simp

end GaugePhase

/-! ### The instances at the step data -/

section Step

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]

/-- **The one-step block phases of the step** (QED3.tex 31a47c5 eq:rg-step-block-transformation
l.10672–10678: `𝒜_k(𝓑_k + 𝒞)`, `𝒜_k(-𝓑_k - 𝒞)`; no `ζ`: the block Gaussian is at `𝒯`, the action
at `𝒯 + 𝒵`, l.10801–10808): `χ_B` at the total connection `B = 𝓑_k + 𝒞 + A_χ` on the level-`k`
torus `(ℤ/L^k (L N))³`, with `𝓑_k = H_k^ph A_k^min(A')` (`chamberPhotonField` of
`chamberBlockMinimizer`), `𝒞 = 𝒞'_L` (`Extraction.connectionScale`) and the seam `A_χ`
(`chamberSeamField`; link variables, `q = e_k`). -/
def chamberStepBlockPhase (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ)
    (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) :
    (Fin 3 → ZMod (L * N)) → ℂˣ :=
  chamberBlockPhase L k N q (chamberPhotonField L k (L * N) rfl (chamberBlockMinimizer L N k A') +
    (Extraction.connectionScale L (L ^ k) N (C', 0)).1 + chamberSeamField (L ^ k * (L * N)) αχ)

/-- **The outgoing phases of the step** `ω_y = e^{i e_k ω_k(A')(x_y)}` (QED3.tex 31a47c5
l.10674–10682): `chamberOutgoingPhase` at the gauge function `ω_k(A')` of the background
(`chamberBackgroundGauge`, the print's sign) read on the level-`k` torus `(ℤ/L^k (L N))³`. -/
def chamberStepOutgoingPhase (q : ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :
    (Fin 3 → ZMod N) → ℂˣ :=
  chamberOutgoingPhase L k N (T := L ^ k * (L * N)) q
    (siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A'))

/-- **The block phases of the step after the background identity** (QED3.tex 31a47c5
l.10577–10580, l.10777–10798): `χ_{𝓑_k + 𝒞 + A_χ}(z) = χ_{𝒯 + A_χ}(z) u(z)⁻¹ ω_z(π z)`,
`𝒯 = 𝒜 + 𝒞`, `𝒜 = L^{1/2} H_{k+1}^ph A'` (`= 𝒜'_L`), `u` the gauge `e^{i e_k ω_k(A')}` at the unit
sites. -/
theorem chamberStepBlockPhase_eq (h : L ^ k * (L * N) = L ^ (k + 1) * N)
    (q : ℝ) (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) :
    chamberStepBlockPhase L k N q αχ A' C' = fun z ↦
      chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
          chamberPhotonField L (k + 1) N h A' + (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
            chamberSeamField (L ^ k * (L * N)) αχ) z *
        (chamberUnitGaugePhase L k N q
          (siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A')) z)⁻¹ *
        chamberStepOutgoingPhase L k N q A' (torusBlockIndex L N z) := by
  rw [chamberStepBlockPhase, chamberPhotonField_chamberBlockMinimizer_eq_sub_gradient L N k rfl h,
    sub_add_eq_add_sub, sub_add_eq_add_sub, chamberBlockPhase_sub_gradient]
  rfl

/-- **The averages of the step after the change of variables** (QED3.tex 31a47c5
l.10777–10798): `𝒜_k(𝓑_k + 𝒞 + A_χ) diag(u) = diag(ω) 𝒜_k(𝒯 + A_χ)`, with the outgoing phases
`ω = chamberStepOutgoingPhase` of `stepTransform` and the gauge-free total connection
`𝒯 + A_χ = 𝒜 + 𝒞 + A_χ`. -/
theorem blockAverageUnits_chamberStepBlockPhase {s : Type*} [Fintype s]
    [DecidableEq s] (h : L ^ k * (L * N) = L ^ (k + 1) * N) (q : ℝ)
    (αχ : Set.powersetCard (Fin 3) 1 → ℝ) (A' : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ)
    (C' : LatticeLink (Fin 3 → ZMod (L * L ^ k * N)) (Fin 3) → ℂ) :
    blockAverageUnits (s := s) (torusBlockIndex L N) (chamberStepBlockPhase L k N q αχ A' C') *
        diagonal (fun a : (Fin 3 → ZMod (L * N)) × s ↦ (chamberUnitGaugePhase L k N q
          (siteTransport (towerSize_eq k) (chamberBackgroundGauge L N k A')) a.1 : ℂ)) =
      diagonal (fun a : (Fin 3 → ZMod N) × s ↦ (chamberStepOutgoingPhase L k N q A' a.1 : ℂ)) *
        blockAverageUnits (s := s) (torusBlockIndex L N)
          (chamberBlockPhase L k N q ((((L : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) •
            chamberPhotonField L (k + 1) N h A' +
              (Extraction.connectionScale L (L ^ k) N (C', 0)).1 +
                chamberSeamField (L ^ k * (L * N)) αχ)) := by
  rw [chamberStepBlockPhase, chamberPhotonField_chamberBlockMinimizer_eq_sub_gradient L N k rfl h,
    sub_add_eq_add_sub, sub_add_eq_add_sub]
  exact blockAverageUnits_chamberBlockPhase_sub_gradient L k N q _ _

end Step

/-! ### The photon domain -/

section Domain

variable (L : ℕ) [NeZero L] (k N : ℕ) [NeZero N]

/-- **The photon domain** `Dom_k` (QED3.tex 31a47c5 l.6221–6224: "the real bond fields `A` on the
unit lattice for which `H_k^ph A ∈ ¼ R̃_k`"; notation l.22264): `R̃_k` is the split gauge domain of
the fine torus `(ℤ/n N)³`, `n N = L^k N` (`Extraction.gaugeDomain`: `B = B₀ + B₁`, the three
norms of `B₁` and of a real-gauge representative of `B₀` on every enlarged cube strictly below the
thresholds, l.6212–6220), at the printed thresholds `t_{i,k} = e_k^{-3/4 + iε}`
(`connectionThreshold`, l.6211) times `1/4`, cube side `M`, radius `L M` and Hölder exponent `α`
(l.4287); link variables (`chamberPhotonField`); every real harmonic part is allowed. -/
def chamberPhotonDomain (n : ℕ) (hn : n * N = L ^ k * N) (M : ℕ) (e ε α : ℝ) :
    Set (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) :=
  {A | chamberPhotonField L k N hn A ∈ Extraction.gaugeDomain (ι := Fin 3) n N M ((L : ℝ) * M) α
    (connectionThreshold e ε 1 / 4) (connectionThreshold e ε 2 / 4) (connectionThreshold e ε 3 / 4)}

/-- **Witness**: the zero field lies in `Dom_k` at every positive charge. -/
theorem zero_mem_chamberPhotonDomain (n : ℕ) (hn : n * N = L ^ k * N) (M : ℕ) {e : ℝ}
    (he : 0 < e) (ε α : ℝ) :
    (0 : LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℝ) ∈ chamberPhotonDomain L k N n hn M e ε α := by
  have h0 : chamberPhotonField L k N hn 0 = 0 := by
    funext l
    simp [chamberPhotonField]
  have hpos : ∀ i : ℕ, 0 < connectionThreshold e ε i / 4 := fun i ↦
    div_pos (Real.rpow_pos_of_pos he _) (by norm_num)
  simp only [chamberPhotonDomain, Set.mem_ofPred_eq, h0]
  exact (Extraction.zero_mem_connectionDomain (ι := Fin 3) (M := M) (R := (L : ℝ) * M) (θ := α)
    n N (hpos 1) (hpos 2) (hpos 3) one_pos one_pos).1

end Domain

/-! ### The polymer set -/

section Polymers

open Classical in
/-- **The polymer set** `𝒫_k` (QED3.tex 31a47c5 l.8551: "the collection of face-connected polymers
of `M`-cubes on this torus"; the index set of `∑_X M_k(X, B) = b_k - D_k(B)`, l.12751, and of the
determinant quotient, l.12820–12825): the wall-connected sets of cubes of the cube torus
`(ℤ/K)³` (`K = ℓ/M`; C9's `Λp`). -/
def connectedPolymers (K : ℕ) [NeZero K] : Finset (Finset (Fin 3 → ZMod K)) :=
  univ.filter fun X ↦ ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected

theorem mem_connectedPolymers {K : ℕ} [NeZero K] {X : Finset (Fin 3 → ZMod K)} :
    X ∈ connectedPolymers K ↔
      ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected := by
  classical
  simp [connectedPolymers]

/-- **Every single cube is a connected polymer**: `{c} ∈ 𝒫` (the hypothesis of
`chamberStepInteraction_eq_sum_map_localInteraction` and `sum_localInteraction` at `𝒫_k`). -/
theorem singleton_mem_connectedPolymers {K : ℕ} [NeZero K] (c : Fin 3 → ZMod K) :
    ({c} : Finset (Fin 3 → ZMod K)) ∈ connectedPolymers K :=
  mem_connectedPolymers.2 (by
    rw [Finset.coe_singleton]
    exact SimpleGraph.Connected.of_subsingleton)

/-- **Reblocking maps `𝒫_k` into `𝒫_{k+1}`** (QED3.tex 31a47c5 l.9594–9599, `X̄^L = L Y`): the
blocks met by a polymer of `(ℤ/L K)³` form a polymer of `(ℤ/K)³`
(`connected_induce_image_torusCoarse`). -/
theorem image_connectedPolymers_subset (L K : ℕ) [NeZero L] [NeZero K] :
    (connectedPolymers (L * K)).image (fun X ↦ X.image (torusCoarse L K)) ⊆
      connectedPolymers K := by
  intro Y hY
  obtain ⟨X, hX, rfl⟩ := Finset.mem_image.1 hY
  exact mem_connectedPolymers.2 (connected_induce_image_torusCoarse (mem_connectedPolymers.1 hX))

variable {L K : ℕ} [NeZero L] [NeZero K]

/-- **The block of the cube `L y + o`** is `y`, for offsets `o < L`. -/
theorem torusCoarse_natCast_mul_add (y : Fin 3 → ZMod K) (o : Fin 3 → ℕ) (ho : ∀ i, o i < L) :
    torusCoarse L K (fun i ↦ ((L * (y i).val + o i : ℕ) : ZMod (L * K))) = y := by
  funext i
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hy := ZMod.val_lt (y i)
  have hlt : L * (y i).val + o i < L * K :=
    calc L * (y i).val + o i < L * (y i).val + L := by have := ho i; omega
      _ = L * ((y i).val + 1) := by ring
      _ ≤ L * K := Nat.mul_le_mul_left _ hy
  simp only [torusCoarse, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_add_div hL,
    Nat.div_eq_of_lt (ho i), add_zero, ZMod.natCast_zmod_val]

/-- **A cube is joined to the corner of its block inside the blocks of `Y`**: within
`{x | ⌊x/L⌋ ∈ Y}` every cube reaches the corner `L ⌊x/L⌋` of its block (descending the offsets). -/
theorem reachableIn_corner_of_torusCoarse_mem {Y : Finset (Fin 3 → ZMod K)} :
    ∀ (n : ℕ) (x : Fin 3 → ZMod (L * K)), ∑ i, (x i).val % L = n → torusCoarse L K x ∈ Y →
      (cubeWallGraph (Fin 3) (ZMod (L * K))).ReachableIn {x | torusCoarse L K x ∈ Y} x
        (fun i ↦ ((L * (torusCoarse L K x i).val : ℕ) : ZMod (L * K))) := by
  intro n
  induction n with
  | zero =>
    intro x hx hxY
    have h0 : ∀ i, (x i).val % L = 0 := fun i ↦
      (Finset.sum_eq_zero_iff.1 hx) i (Finset.mem_univ i)
    have hc : (fun i ↦ ((L * (torusCoarse L K x i).val : ℕ) : ZMod (L * K))) = x := by
      funext i
      have hv : (torusCoarse L K x i).val = (x i).val / L := by
        simp only [torusCoarse, ZMod.val_natCast]
        exact Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (ZMod.val_lt (x i)))
      rw [hv, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero (h0 i)), ZMod.natCast_zmod_val]
    rw [hc]
    exact ReachableIn.refl (show x ∈ {x | torusCoarse L K x ∈ Y} from hxY)
  | succ n ih =>
    intro x hx hxY
    obtain ⟨i, -, hi⟩ : ∃ i ∈ (Finset.univ : Finset (Fin 3)), (x i).val % L ≠ 0 := by
      by_contra h
      push Not at h
      rw [Finset.sum_eq_zero fun i _ ↦ h i (Finset.mem_univ i)] at hx
      exact Nat.zero_ne_add_one n hx
    have hLpos : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    have hL2 : 2 ≤ L := by
      by_contra h
      have hL1 : L = 1 := by omega
      have h1 : ∀ v : ℕ, v % L = 0 := fun v ↦ by rw [hL1, Nat.mod_one]
      exact hi (h1 _)
    have hLK : 1 < L * K :=
      lt_of_lt_of_le (by omega) (Nat.le_mul_of_pos_right L (Nat.pos_of_ne_zero (NeZero.ne K)))
    have hv1 : 1 ≤ (x i).val := by
      by_contra h
      exact hi (by rw [show (x i).val = 0 by omega, Nat.zero_mod])
    have hone : (1 : ZMod (L * K)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hLK]
    set x' := x - Pi.single i 1 with hx'def
    have hxi : (x' i).val = (x i).val - 1 := by
      rw [hx'def, Pi.sub_apply, Pi.single_eq_same, ZMod.val_sub (by rw [hone]; exact hv1), hone]
    have hxj : ∀ j, j ≠ i → x' j = x j := fun j hj ↦ by
      rw [hx'def, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
    have hblock : torusCoarse L K x' = torusCoarse L K x := by
      by_contra h
      exact hi (val_mod_eq_zero_of_torusCoarse_sub_single_ne x i h)
    have hmod : (x' i).val % L + 1 = (x i).val % L := by
      rw [hxi]
      obtain ⟨a, b, hb, hab⟩ : ∃ a b, b < L ∧ (x i).val = L * a + b :=
        ⟨(x i).val / L, (x i).val % L, Nat.mod_lt _ hLpos, (Nat.div_add_mod _ L).symm⟩
      rw [hab] at hi ⊢
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb] at hi
      rw [Nat.add_sub_assoc (by omega : 1 ≤ b), Nat.mul_add_mod, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (by omega : b - 1 < L), Nat.mod_eq_of_lt hb]
      omega
    have hsum : ∑ j, (x' j).val % L = n := by
      have hsplit : ∀ j, (x' j).val % L + (if j = i then 1 else 0) = (x j).val % L := fun j ↦ by
        by_cases hj : j = i
        · rw [hj, ite_eq_left rfl]
          exact hmod
        · rw [ite_eq_right hj, add_zero, hxj j hj]
      have := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) ↦ hsplit j
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), hx] at this
      omega
    have hx'Y : torusCoarse L K x' ∈ Y := by rw [hblock]; exact hxY
    have hadj : (cubeWallGraph (Fin 3) (ZMod (L * K))).Adj x x' := by
      rw [cubeWallGraph_adj_iff]
      refine ⟨fun h ↦ ?_, i, Or.inr (by rw [hx'def, sub_add_cancel])⟩
      have h' : (x i).val = (x' i).val := congrArg (fun z ↦ (z i).val) h
      omega
    have key := ih x' hsum hx'Y
    rw [hblock] at key
    exact (ReachableIn.of_adj (s := {x | torusCoarse L K x ∈ Y}) hxY hx'Y hadj).trans key

/-- **The corners of adjacent blocks are joined inside the blocks of `Y`**. -/
theorem reachableIn_corner_of_adj {Y : Finset (Fin 3 → ZMod K)} {y y' : Fin 3 → ZMod K}
    (hy : y ∈ Y) (hy' : y' ∈ Y) (h : (cubeWallGraph (Fin 3) (ZMod K)).Adj y y') :
    (cubeWallGraph (Fin 3) (ZMod (L * K))).ReachableIn {x | torusCoarse L K x ∈ Y}
      (fun i ↦ ((L * (y i).val : ℕ) : ZMod (L * K)))
      (fun i ↦ ((L * (y' i).val : ℕ) : ZMod (L * K))) := by
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hc : ∀ w : Fin 3 → ZMod K,
      torusCoarse L K (fun i ↦ ((L * (w i).val : ℕ) : ZMod (L * K))) = w := fun w ↦ by
    have h := torusCoarse_natCast_mul_add (L := L) w (fun _ ↦ 0) fun _ ↦ hL
    simp only [add_zero] at h
    exact h
  -- the step from the block `w` to the block `w + eᵢ`
  have step : ∀ (w : Fin 3 → ZMod K) (i : Fin 3), w ∈ Y → w + Pi.single i 1 ∈ Y →
      w ≠ w + Pi.single i 1 →
      (cubeWallGraph (Fin 3) (ZMod (L * K))).ReachableIn {x | torusCoarse L K x ∈ Y}
        (fun j ↦ ((L * (w j).val : ℕ) : ZMod (L * K)))
        (fun j ↦ ((L * ((w + Pi.single i 1 : Fin 3 → ZMod K) j).val : ℕ) : ZMod (L * K))) := by
    intro w i hw hw' hne
    set z : Fin 3 → ZMod (L * K) :=
      fun j ↦ ((L * (w j).val + (if j = i then L - 1 else 0) : ℕ) : ZMod (L * K)) with hzdef
    have hzc : torusCoarse L K z = w :=
      torusCoarse_natCast_mul_add w (fun j ↦ if j = i then L - 1 else 0) fun j ↦ by
        split_ifs <;> omega
    have hzY : z ∈ {x | torusCoarse L K x ∈ Y} := by
      simp only [Set.mem_ofPred_eq, hzc]
      exact hw
    have hzz : z + Pi.single i 1 = fun j ↦ ((L * ((w + Pi.single i 1 : Fin 3 → ZMod K) j).val : ℕ) :
        ZMod (L * K)) := by
      funext j
      by_cases hj : j = i
      · rw [hj]
        have hval : (w i + 1).val = ((w i).val + 1) % K := by
          rw [ZMod.val_add, ZMod.val_one_eq_one_mod, Nat.add_mod_mod]
        simp only [hzdef, Pi.add_apply, Pi.single_eq_same, ↓reduceIte, hval]
        rw [show (1 : ZMod (L * K)) = ((1 : ℕ) : ZMod (L * K)) from Nat.cast_one.symm,
          ← Nat.cast_add, ZMod.natCast_eq_natCast_iff', ← Nat.mul_mod_mul_left, Nat.mod_mod]
        congr 1
        rw [Nat.mul_add, mul_one]
        omega
      · simp only [hzdef, Pi.add_apply, Pi.single_eq_of_ne hj, ite_eq_right hj, add_zero]
    have hK1 : (1 : ZMod K) ≠ 0 := fun h1 ↦ hne (by
      rw [show (Pi.single i (1 : ZMod K) : Fin 3 → ZMod K) = 0 from Pi.single_eq_zero_iff.2 h1,
        add_zero])
    have hz1 : z ≠ z + Pi.single i 1 := by
      intro hz
      have h0 : (Pi.single i (1 : ZMod (L * K)) : Fin 3 → ZMod (L * K)) = 0 := by
        have := congrArg (· - z) hz
        simpa using this.symm
      have h1 : (1 : ZMod (L * K)) = 0 := by simpa using congrFun h0 i
      have hK : 1 < K := by
        rcases Nat.lt_or_ge 1 K with hK | hK
        · exact hK
        · exfalso
          have : K = 1 := le_antisymm hK (Nat.pos_of_ne_zero (NeZero.ne K))
          subst this
          exact hK1 (Subsingleton.elim _ _)
      have hLK : 1 < L * K := lt_of_lt_of_le hK (Nat.le_mul_of_pos_left K hL)
      have := congrArg ZMod.val h1
      rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hLK, ZMod.val_zero] at this
      exact one_ne_zero this
    have hz'Y : z + Pi.single i 1 ∈ {x | torusCoarse L K x ∈ Y} := by
      rw [hzz]
      simp only [Set.mem_ofPred_eq, hc]
      exact hw'
    have hadj : (cubeWallGraph (Fin 3) (ZMod (L * K))).Adj z (z + Pi.single i 1) :=
      (cubeWallGraph_adj_iff).2 ⟨hz1, i, Or.inl rfl⟩
    have hA := reachableIn_corner_of_torusCoarse_mem (Y := Y) _ z rfl (by rw [hzc]; exact hw)
    rw [hzc] at hA
    rw [← hzz]
    exact hA.symm.trans (ReachableIn.of_adj hzY hz'Y hadj)
  obtain ⟨hne, i, hi | hi⟩ := (cubeWallGraph_adj_iff).1 h
  · subst hi
    exact step y i hy hy' hne
  · subst hi
    exact (step y' i hy' hy fun e ↦ hne e.symm).symm

/-- **Every polymer of `(ℤ/K)³` is the reblocking of a polymer of `(ℤ/L K)³`**: the cubes of its
blocks form a wall-connected set (each block is joined to its corner, and the corners of adjacent
blocks are joined) whose blocks are the polymer. -/
theorem exists_mem_connectedPolymers_image_eq {Y : Finset (Fin 3 → ZMod K)}
    (hY : Y ∈ connectedPolymers K) :
    ∃ X ∈ connectedPolymers (L * K), X.image (torusCoarse L K) = Y := by
  classical
  have hL : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
  have hc : ∀ w : Fin 3 → ZMod K,
      torusCoarse L K (fun i ↦ ((L * (w i).val : ℕ) : ZMod (L * K))) = w := fun w ↦ by
    have h := torusCoarse_natCast_mul_add (L := L) w (fun _ ↦ 0) fun _ ↦ hL
    simp only [add_zero] at h
    exact h
  set X : Finset (Fin 3 → ZMod (L * K)) := Finset.univ.filter fun x ↦ torusCoarse L K x ∈ Y
    with hXdef
  have hXs : (X : Set (Fin 3 → ZMod (L * K))) = {x | torusCoarse L K x ∈ Y} := by
    ext x
    simp [hXdef]
  refine ⟨X, mem_connectedPolymers.2 ?_, ?_⟩
  · have hYc := connected_induce_iff_forall_reachableIn.1 (mem_connectedPolymers.1 hY)
    obtain ⟨⟨y₀, hy₀⟩, hYr⟩ := hYc
    rw [hXs, connected_induce_iff_forall_reachableIn]
    refine ⟨⟨fun i ↦ ((L * (y₀ i).val : ℕ) : ZMod (L * K)), by
      simp only [Set.mem_ofPred_eq, hc]; exact hy₀⟩, fun u hu v hv ↦ ?_⟩
    have hcorner : ∀ {a b : Fin 3 → ZMod K}, a ∈ Y → b ∈ Y →
        (cubeWallGraph (Fin 3) (ZMod (L * K))).ReachableIn {x | torusCoarse L K x ∈ Y}
          (fun i ↦ ((L * (a i).val : ℕ) : ZMod (L * K)))
          (fun i ↦ ((L * (b i).val : ℕ) : ZMod (L * K))) := by
      intro a b ha hb
      refine (hYr a ha b hb).induction (P := fun t ↦ t ∈ Y ∧
        (cubeWallGraph (Fin 3) (ZMod (L * K))).ReachableIn {x | torusCoarse L K x ∈ Y}
          (fun i ↦ ((L * (a i).val : ℕ) : ZMod (L * K)))
          (fun i ↦ ((L * (t i).val : ℕ) : ZMod (L * K)))) ⟨ha, ReachableIn.refl (by
            simp only [Set.mem_ofPred_eq, hc]; exact ha)⟩ (fun t t' ht ht' hadj hP ↦
            ⟨ht', hP.2.trans (reachableIn_corner_of_adj ht ht' hadj)⟩) |>.2
    exact (reachableIn_corner_of_torusCoarse_mem (Y := Y) _ u rfl hu).trans
      ((hcorner (a := torusCoarse L K u) (b := torusCoarse L K v) hu hv).trans
        (reachableIn_corner_of_torusCoarse_mem (Y := Y) _ v rfl hv).symm)
  · ext y
    simp only [Finset.mem_image, hXdef, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦
      ⟨fun i ↦ ((L * (y i).val : ℕ) : ZMod (L * K)), by rw [hc]; exact hy, hc y⟩⟩

/-- **The polymer set of the next level is the reblocking of `𝒫_k`** (RV71 T6; QED3.tex 31a47c5
l.8551, l.9594–9599): `𝒫_k.image (X ↦ X̄^L) = 𝒫_{k+1}`, i.e.
`(connectedPolymers (L K)).image (·.image (torusCoarse L K)) = connectedPolymers K`. -/
theorem image_connectedPolymers :
    (connectedPolymers (L * K)).image (fun X ↦ X.image (torusCoarse L K)) =
      connectedPolymers K := by
  refine (image_connectedPolymers_subset L K).antisymm fun Y hY ↦ ?_
  obtain ⟨X, hX, hXY⟩ := exists_mem_connectedPolymers_image_eq (L := L) hY
  exact Finset.mem_image.2 ⟨X, hX, hXY⟩

end Polymers

end AbelianGauge

/-- info: 'AbelianGauge.singleton_mem_connectedPolymers' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AbelianGauge.singleton_mem_connectedPolymers
