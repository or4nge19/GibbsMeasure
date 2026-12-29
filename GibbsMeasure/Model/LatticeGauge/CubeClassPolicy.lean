/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BlockSumTwistCubeGauge
public import GibbsMeasure.Model.LatticeGauge.RegularClass
public import GibbsMeasure.Model.LatticeGauge.WilsonSymmetry
public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainAction

/-!
# The class of cubes of CMP 99b (3.35) as a box policy, and the plaquettes in one cube

T. Bałaban, CMP 99 (1985), 389, p. 396 (PDF p. 396): "For each cube □ of this class there exists a
unique index j, 0 ≤ j ≤ k, such that □ ⊂ B^j(Λ_j) ∪ B^{j+1}(Λ_{j+1}), □ ∩ B^j(Λ_j) ≠ ∅, and □ is a
union of several big blocks of the lattice T_{L^{-j}}, which implies that its size in the lattice
T_η is O(1)ML^jη. Here O(1) will mean a number ≥ 10."; (3.35): "there exists a gauge
transformation u on □ such that U^u = e^{iηA}. and if the index of □ is j, then |A| <
O(1)Mα₀(L^jη)⁻¹, |∇^ηA| < O(1)Mα₀(L^jη)⁻² on □, where O(1)M is a size of □ in T_{L^{-j}}".

* `cubeClassPolicy`: the cubes of index `j` as a box policy for the carrier's `HasCubeGaugeOn`;
* `IsCubeClassBackground`: (3.35) at every index, `ξ = L^{-j}`, `b = s M α₀`;
* `HasCubeGaugeOn.norm_plaquetteHolonomy_sub_one_le`: from the gauge on one box, every plaquette
  whose four links are links of the policy at that box has `‖U(∂p) − 1‖ ≤ ξ² (2b + 16 (2b)²)`;
* `IsCubeClassBackground.norm_plaquetteHolonomy_sub_one_le`: the same at a cube of the class of
  index `j`, for the plaquettes with their four corners in the cube, `ξ = L^{-j}`.

READINGS (registered): the links of a cube are its INNER links (both end points in the box; the
carrier's `HasCubeGauge` reads Bałaban's "on □" as the links meeting the box; the inner form is the
weaker hypothesis, and statements proved from it hold under the other by `HasCubeGaugeOn.of_le`);
`B^j(Λ_j) ∪ B^{j+1}(Λ_{j+1})` is read on the bare sites as "in `Ω 0` with layer `j` or `j + 1`"
(`Multiscale.layer`); the side `s` (Bałaban's `O(1) ≥ 10`) is FIXED (a binder); the field is
`Y = (η/ξ) A` at `ξ = L^{-j}`, which makes the two bounds `‖Y‖, ‖∇^ξ Y‖ < s M α₀` for every bare
spacing `η`. The print's `Ω₀` of the class is the collar of the big blocks within `RM` of `Ω₁`
(`Λ₀ = Ω₀ ∖ Ω₁`, PDF p. 396), here the first domain of the given sequence; each cube of the print
carries the bound of its own size `O(1) M`, here one number `s` of blocks per side. NOT HERE:
(3.36); the covering of the domains by cubes of the class (a displayed hypothesis of any statement
on all plaquettes; it fails at a fixed side for thin layers when `L ≥ 3`).
-/

@[expose] public section

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]

section OneCube

variable {M : ℕ}

/-- RV158-e. Compiled: on ONE box with the cube gauge at a policy, a plaquette whose four links are
links of the policy at that box has `‖U(∂p) − 1‖ ≤ ξ² (2b + 16 (2b)²)` when `0 < ξ ≤ 1` and
`8 b ≤ 1`; and its instance at a cube of the class of index `j` (`ξ = L^{-j}`, `b = s M α₀`, the
plaquettes with four corners in the cube). Not compiled: a cube of the class in any sequence; a
background of the class with a plaquette different from `1`; a covering of a domain by cubes of
the class; anything of (3.36).

Said first: one box, the plaquettes whose four links are links of the policy at that box; no
covering of a domain; nothing of (3.36).

**The plaquettes in one cube of the gauge condition** (CMP 99b (3.35), PDF p. 396, read through
`HasCubeGaugeOn`): if `U^u = exp (i ξ Y)` on the links of the box with `‖Y‖ < b` and
`‖∇^ξ Y‖ < b` on the gradient cells, `0 < ξ ≤ 1` and `8 b ≤ 1`, then every plaquette whose four
links are links of the policy at the box has `‖U(∂p) − 1‖ ≤ ξ² (2b + 16 (2b)²)`: the curl of
`ξ Y` at `p` is `ξ² (∇_{μ} Y(x, ν) − ∇_{ν} Y(x, μ))` (the two gradient cells lie on the four
links), and `norm_plaquetteHolonomy_expUnitary_sub_one_le_of_curlC` at `η = ξ`, `r = 2b`. -/
theorem HasCubeGaugeOn.norm_plaquetteHolonomy_sub_one_le
    {B : (ι → ZMod M) → ℕ → LatticeLink (ι → ZMod M) ι → Prop} {G : Subgroup (unitary A)}
    {hG : IsClosed (G : Set (unitary A))} {Ξ : Set (ι → ZMod M)} {ξ : ℝ} {side : ℕ} {b : ℝ}
    {U : LatticeLink (ι → ZMod M) ι → unitary A}
    (h : HasCubeGaugeOn (Pi.single · 1) B G hG Ξ ξ side b U) {x₀ : ι → ZMod M} {s : ℕ}
    (hs : s ≤ side) (hbox : latticeBox (Pi.single · 1) x₀ s ⊆ Ξ) (hξ0 : 0 < ξ) (hξ1 : ξ ≤ 1)
    (hb : 8 * b ≤ 1) (p : LatticePlaquette (ι → ZMod M) ι)
    (hp : ∀ l ∈ p.links (Pi.single · 1), B x₀ s l) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      ξ ^ 2 * (2 * b + 16 * (2 * b) ^ 2) := by
  classical
  obtain ⟨u, Y, -, hY, hgrad⟩ := h x₀ s hs hbox
  have h1 : B x₀ s ⟨p.site, p.dir1⟩ := hp _ (by simp [LatticePlaquette.mem_links])
  have h2 : B x₀ s ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ :=
    hp _ (by simp [LatticePlaquette.mem_links])
  have h3 : B x₀ s ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ :=
    hp _ (by simp [LatticePlaquette.mem_links])
  have h4 : B x₀ s ⟨p.site, p.dir2⟩ := hp _ (by simp [LatticePlaquette.mem_links])
  have hb0 : 0 ≤ b := (norm_nonneg _).trans (hY _ h1).2.1.le
  let Z : LatticeLink (ι → ZMod M) ι → selfAdjoint A := fun l ↦ if B x₀ s l then ξ • Y l else 0
  have hZB : ∀ l, B x₀ s l → Z l = ξ • Y l := fun l hl ↦ ite_eq_left hl
  have hc : plaquetteHolonomy (Pi.single · 1)
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) u U) p =
        plaquetteHolonomy (Pi.single · 1) (fun l ↦ selfAdjoint.expUnitary (Z l)) p :=
    plaquetteHolonomy_congr_of_links fun l hl ↦ by
      simp only [(hY l (hp l hl)).1, hZB l (hp l hl)]
  rw [← norm_plaquetteHolonomy_gaugeTransform_sub_one (e := (Pi.single · 1)) u U p, hc]
  have hZn : ∀ l, ‖(Z l : A)‖ ≤ ξ * (2 * b) := fun l ↦ by
    by_cases hl : B x₀ s l
    · rw [hZB l hl, selfAdjoint.val_smul, norm_smul, Real.norm_of_nonneg hξ0.le]
      have hYl : ‖(Y l : A)‖ < b := (hY l hl).2.1
      exact mul_le_mul_of_nonneg_left (by linarith) hξ0.le
    · have hZ0 : Z l = 0 := ite_eq_right hl
      simp only [hZ0, ZeroMemClass.coe_zero, norm_zero]
      exact mul_nonneg hξ0.le (by linarith)
  refine norm_plaquetteHolonomy_expUnitary_sub_one_le_of_curlC Z hξ0.le hξ1 (by linarith) hZn p
    ?_
  have hξ2 : ξ ^ 2 * ξ⁻¹ = ξ := by
    rw [pow_two, mul_assoc, mul_inv_cancel₀ hξ0.ne', mul_one]
  have hcurl : curlC (Pi.single · 1) (fun l ↦ (Z l : A)) p =
      ξ ^ 2 • (latticeGrad (Pi.single · 1) ξ (fun l ↦ (Y l : A)) p.dir1 ⟨p.site, p.dir2⟩ -
        latticeGrad (Pi.single · 1) ξ (fun l ↦ (Y l : A)) p.dir2 ⟨p.site, p.dir1⟩) := by
    rw [curlC, curl_apply, latticeGrad_apply, latticeGrad_apply]
    simp only [hZB _ h1, hZB _ h2, hZB _ h3, hZB _ h4, selfAdjoint.val_smul, smul_sub,
      smul_smul, hξ2]
    abel
  have hg1 := hgrad ⟨p.site, p.dir2⟩ p.dir1 (show _ ∧ _ ∧ _ from ⟨h4, h2, h1⟩)
  have hg2 := hgrad ⟨p.site, p.dir1⟩ p.dir2 (show _ ∧ _ ∧ _ from ⟨h1, h3, h4⟩)
  rw [hcurl, norm_smul, Real.norm_of_nonneg (pow_nonneg hξ0.le 2)]
  calc ξ ^ 2 * ‖latticeGrad (Pi.single · 1) ξ (fun l ↦ (Y l : A)) p.dir1 ⟨p.site, p.dir2⟩ -
        latticeGrad (Pi.single · 1) ξ (fun l ↦ (Y l : A)) p.dir2 ⟨p.site, p.dir1⟩‖
      ≤ ξ ^ 2 * (‖latticeGrad (Pi.single · 1) ξ (fun l ↦ (Y l : A)) p.dir1 ⟨p.site, p.dir2⟩‖ +
        ‖latticeGrad (Pi.single · 1) ξ (fun l ↦ (Y l : A)) p.dir2 ⟨p.site, p.dir1⟩‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ ξ ^ 2 * (2 * b) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)

end OneCube

section Policy

/-- RV158-d. Compiled: two definitions. The policy holds at a box and a link when the box has
exactly `s` blocks of side `M L^j` per side, its corner is a multiple of `M L^j`, every site of
it is in `Ω 0` with layer `j` or `j + 1`, some site has layer `j`, and both end points of the
link are in the box. READINGS of CMP 99b (3.35) (PDF p. 396): the links of a cube are its inner
links; `B^j(Λ_j) ∪ B^{j+1}(Λ_{j+1})` is read on bare sites through `Multiscale.layer`; `Ω 0` is
the first domain of the given sequence, where the print takes `Λ₀ = Ω₀∖Ω₁` with `Ω₀` the big
blocks within `RM` of `Ω₁`; the number `s` of blocks per side is ONE number, where the cubes of
the print are unions of several big blocks of size `O(1) M`, `O(1) ≥ 10`, each with the bound of
its own size: the class at several sides is the conjunction of this predicate over them. Not
compiled: that a cube of the class exists in a given sequence; the uniqueness of the index;
(3.36); any covering of a domain.

**The cubes of index `j` of the class of CMP 99b (3.35)** (PDF p. 396), as a box policy:
aligned to the big blocks `M L^j`, `s` big blocks per side, inside the layers `j`, `j + 1` of
`Ω 0`, meeting the layer `j`; the links are the inner links of the box (a READING of "on □"). -/
def cubeClassPolicy (L N K M s : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (j : ℕ) :
    (ι → ZMod (towerSize L N K)) → ℕ → LatticeLink (ι → ZMod (towerSize L N K)) ι → Prop :=
  fun x₀ n l ↦ n + 1 = s * (M * L ^ j) ∧ (∀ μ, M * L ^ j ∣ (x₀ μ).val) ∧
    (∀ x ∈ latticeBox (Pi.single · 1) x₀ n, x ∈ Ω 0 ∧
      (Multiscale.layer K Ω x = j ∨ Multiscale.layer K Ω x = j + 1)) ∧
    (∃ x ∈ latticeBox (Pi.single · 1) x₀ n, Multiscale.layer K Ω x = j) ∧
    l.IsInner (Pi.single · 1) (latticeBox (Pi.single · 1) x₀ n)

/-- RV158-d. Compiled: two definitions. The policy holds at a box and a link when the box has
exactly `s` blocks of side `M L^j` per side, its corner is a multiple of `M L^j`, every site of
it is in `Ω 0` with layer `j` or `j + 1`, some site has layer `j`, and both end points of the
link are in the box. READINGS of CMP 99b (3.35) (PDF p. 396): the links of a cube are its inner
links; `B^j(Λ_j) ∪ B^{j+1}(Λ_{j+1})` is read on bare sites through `Multiscale.layer`; `Ω 0` is
the first domain of the given sequence, where the print takes `Λ₀ = Ω₀∖Ω₁` with `Ω₀` the big
blocks within `RM` of `Ω₁`; the number `s` of blocks per side is ONE number, where the cubes of
the print are unions of several big blocks of size `O(1) M`, `O(1) ≥ 10`, each with the bound of
its own size: the class at several sides is the conjunction of this predicate over them. Not
compiled: that a cube of the class exists in a given sequence; the uniqueness of the index;
(3.36); any covering of a domain.

**CMP 99b (3.35)** (PDF p. 396): the cube gauge condition at every index `j ≤ K`, on the
cubes of `cubeClassPolicy`, at `ξ = L^{-j}` and `b = s M α₀` (Bałaban's `O(1) M α₀`, `O(1) M`
the size of the cube in `T_{L^{-j}}`). Not (3.36). -/
def IsCubeClassBackground (G : Subgroup (unitary A)) (hG : IsClosed (G : Set (unitary A)))
    (L N K M s : ℕ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (α₀ : ℝ)
    (U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) : Prop :=
  ∀ j, j ≤ K → HasCubeGaugeOn (Pi.single · 1) (cubeClassPolicy L N K M s Ω j) G hG
    (↑(Ω 0)) ((L : ℝ) ^ j)⁻¹ (s * (M * L ^ j)) (s * M * α₀) U

/-- RV158-e. Compiled: on ONE box with the cube gauge at a policy, a plaquette whose four links are
links of the policy at that box has `‖U(∂p) − 1‖ ≤ ξ² (2b + 16 (2b)²)` when `0 < ξ ≤ 1` and
`8 b ≤ 1`; and its instance at a cube of the class of index `j` (`ξ = L^{-j}`, `b = s M α₀`, the
plaquettes with four corners in the cube). Not compiled: a cube of the class in any sequence; a
background of the class with a plaquette different from `1`; a covering of a domain by cubes of
the class; anything of (3.36).

Said first: one cube of the class, the plaquettes with their four corners in it; no covering
of the domains (a plaquette in no cube of the class is not reached); nothing of (3.36); the
constant needs `8 s M α₀ ≤ 1` (`α₀` small against `s M`).

**The plaquettes in a cube of the class** (CMP 99b (3.35), PDF p. 396): at a background of the
class, a cube of index `j ≤ K` (`n + 1 = s M L^j`, aligned, inside the layers `j`, `j + 1` of
`Ω 0`, meeting the layer `j`) and a plaquette with its four corners in the cube,
`‖U(∂p) − 1‖ ≤ (L^j)⁻² (2b + 16 (2b)²)`, `b = s M α₀`. -/
theorem IsCubeClassBackground.norm_plaquetteHolonomy_sub_one_le {G : Subgroup (unitary A)}
    {hG : IsClosed (G : Set (unitary A))} {L N K M s : ℕ}
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))} {α₀ : ℝ}
    {U : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A}
    (hU : IsCubeClassBackground G hG L N K M s Ω α₀ U) (hL : 1 ≤ L) {j : ℕ} (hj : j ≤ K)
    {x₀ : ι → ZMod (towerSize L N K)} {n : ℕ} (hn : n + 1 = s * (M * L ^ j))
    (halign : ∀ μ, M * L ^ j ∣ (x₀ μ).val)
    (hlayers : ∀ x ∈ latticeBox (Pi.single · 1) x₀ n, x ∈ Ω 0 ∧
      (Multiscale.layer K Ω x = j ∨ Multiscale.layer K Ω x = j + 1))
    (hmeet : ∃ x ∈ latticeBox (Pi.single · 1) x₀ n, Multiscale.layer K Ω x = j)
    (hb : 8 * (s * M * α₀) ≤ 1) (p : LatticePlaquette (ι → ZMod (towerSize L N K)) ι)
    (hp : p.corners (Pi.single · 1) ⊆ latticeBox (Pi.single · 1) x₀ n) :
    ‖((plaquetteHolonomy (Pi.single · 1) U p : unitary A) : A) - 1‖ ≤
      ((L : ℝ) ^ j)⁻¹ ^ 2 * (2 * (s * M * α₀) + 16 * (2 * (s * M * α₀)) ^ 2) := by
  have hLj : (1 : ℝ) ≤ (L : ℝ) ^ j := one_le_pow₀ (by exact_mod_cast hL)
  refine (hU j hj).norm_plaquetteHolonomy_sub_one_le (s := n) (by omega)
    (fun x hx ↦ Finset.mem_coe.2 (hlayers x hx).1) (inv_pos.2 (by linarith))
    (inv_le_one_of_one_le₀ hLj) hb p fun l hl ↦
      show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨hn, halign, hlayers, hmeet,
        show _ ∧ _ from ⟨hp (show ∃ l' ∈ p.links _, _ from ⟨l, hl, Or.inl rfl⟩),
          hp (show ∃ l' ∈ p.links _, _ from ⟨l, hl, Or.inr rfl⟩)⟩⟩

end Policy

end LatticeGauge
