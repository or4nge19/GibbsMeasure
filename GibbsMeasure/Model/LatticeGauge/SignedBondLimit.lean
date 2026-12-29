/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.BackgroundField.Hypercubic
public import GibbsMeasure.Model.LatticeGauge.VacuumPolarization
public import GibbsMeasure.Mathlib.Data.ZMod.TorusLift

/-!
# The signed bond law of a limit of Hessians of isometry-invariant torus functionals

`YM3/YM3_main.tex` @5d883a6, "Gauge cancellation and the moment tensor" (L43168–43171): "Suppose
the finite totals are invariant under lattice isometries. Their Hessians then satisfy the
corresponding signed bond identity. Pass to the limit in (II-129-74). Reversing either bond changes
its sign, so the identity holds for all oriented bonds."

A lattice isometry `g` (`AffineSignedPerm ι`) acts on the logarithmic fields `Z` of the torus
`(ℤ/N)^ι` (`exp (i Z)` the field) by `latticeIsometryCLM`: the bonds move to the positive
representatives of their images (`linkMap`) and `Z` changes sign on the reversed bonds.

* `polarization_linkMap_of_eventually`: **the signed bond identity of the Hessian** of a functional
  `F` of the logarithmic fields, analytic at `0` and invariant near `0` under `g`:
  `Π(g c, a; g c', a') = ς_g(c) ς_g(c') Π(c, a; c', a')`, `ς_g(c) = ±1` the orientation sign of
  the image of `c` (`polarization`, the second derivative at `0` in the directions `δ_c a`,
  `δ_{c'} a'`);
* `torusLink_linkMap`: the reduction `ℤ^ι → (ℤ/N)^ι` of the bonds commutes with the isometries;
* `signedBondLaw_of_tendsto`: **the limit** — a kernel `Π` on the bonds of `ℤ^ι` that is the
  pointwise limit, as the tori grow, of the colour-averaged real Hessians
  `(#κ)⁻¹ ∑_a Re D²F_N(0)[t_a δ_{pr c}, t_a δ_{pr c'}]` of isometry-invariant torus functionals
  `F_N` satisfies the signed bond law `Π(g c, g c') = ς_g(c) ς_g(c') Π(c, c')` (the hypothesis
  `hcov` of `moment2_eq_of_signedBondLaw`).

At the regular companion of YM3 the functionals are the finite totals `𝒫[E^𝔴]` (II-16-38) of the
regular finite families in the logarithmic chart, their invariance is Proposition II-55-67
(II-55-68 summed over the base points) and the limit is (II-129-74); these are owed at the actual
objects (lgt Divergences YM3-STEP-PROGRAMME).
-/

@[expose] public section

open Filter Topology

namespace LatticeGauge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {A : Type*} [NormedAddCommGroup A]
  [NormedSpace ℂ A]

omit [Fintype ι] [LinearOrder ι] in
/-- The orientation sign as a scalar: `(if s = 1 then a else -a) = s • a`. -/
theorem ite_units_eq_smul (s : ℤˣ) (a : A) :
    (if s = 1 then a else -a) = (((s : ℤ) : ℂ)) • a := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

/-- **The signed bond identity of the Hessian of an isometry-invariant functional** (YM3
L43168–43169, "Their Hessians then satisfy the corresponding signed bond identity"): if `F` is
analytic at `0` and `F (g Z) = F Z` near `0` for the lattice isometry `g` acting on the logarithmic
fields of the torus (`latticeIsometryCLM`), then
`Π(g c, a; g c', a') = ς_g(c) ς_g(c') Π(c, a; c', a')`, `g c` the positive representative of the
image bond (`linkMap`) and `ς_g(c) = g.right.left (g.right.right c.dir)` its orientation sign. -/
theorem polarization_linkMap_of_eventually {N : ℕ} [NeZero N]
    {F : (LatticeLink (ι → ZMod N) ι → A) → ℂ} (hF : AnalyticAt ℂ F 0) (g : AffineSignedPerm ι)
    (hg : ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod N) ι → A),
      F (latticeIsometryCLM (ZMod N) A g Z) = F Z)
    (c c' : LatticeLink (ι → ZMod N) ι) (a a' : A) :
    polarization F (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N)) (MulAction.toPerm g)
        g.right.right (fun i ↦ g.right.left (g.right.right i)) c) a
      (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N)) (MulAction.toPerm g) g.right.right
        (fun i ↦ g.right.left (g.right.right i)) c') a' =
      ((g.right.left (g.right.right c.dir) : ℤ) : ℂ) *
        ((g.right.left (g.right.right c'.dir) : ℤ) : ℂ) * polarization F c a c' a' := by
  have key := fderiv_fderiv_apply_map_eq_of_eventually' hF (latticeIsometryCLM (ZMod N) A g) hg
    (Pi.single c a) (Pi.single c' a')
  rw [latticeIsometryCLM_apply, cubicalFieldCLM_single, cubicalFieldCLM_single,
    ite_units_eq_smul, ite_units_eq_smul, Pi.single_smul, Pi.single_smul] at key
  simp only [map_smul, _root_.smul_apply, smul_eq_mul] at key
  have hs : ((g.right.left (g.right.right c.dir) : ℤ) : ℂ) *
      ((g.right.left (g.right.right c.dir) : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (g.right.left (g.right.right c.dir)) with h | h <;> simp [h]
  have hs' : ((g.right.left (g.right.right c'.dir) : ℤ) : ℂ) *
      ((g.right.left (g.right.right c'.dir) : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (g.right.left (g.right.right c'.dir)) with h | h <;> simp [h]
  unfold polarization
  rw [← key]
  set X := fderiv ℂ (fderiv ℂ F) 0 (Pi.single (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N))
    (MulAction.toPerm g) g.right.right (fun i ↦ g.right.left (g.right.right i)) c) a)
      (Pi.single (linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N)) (MulAction.toPerm g)
        g.right.right (fun i ↦ g.right.left (g.right.right i)) c') a')
  linear_combination (-(X * (((g.right.left (g.right.right c'.dir) : ℤ) : ℂ) *
    ((g.right.left (g.right.right c'.dir) : ℤ) : ℂ)))) * hs - X * hs'

omit [Fintype ι] in
/-- **The reduction `ℤ^ι → (ℤ/N)^ι` commutes with the lattice isometries on the bonds**: the
reduced image of a bond is the image of the reduced bond. -/
theorem torusLink_linkMap (N : ℕ) (g : AffineSignedPerm ι) (c : LatticeLink (ι → ℤ) ι) :
    (⟨ZMod.torusCast N (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g)
        g.right.right (fun i ↦ g.right.left (g.right.right i)) c).site,
      (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
        (fun i ↦ g.right.left (g.right.right i)) c).dir⟩ : LatticeLink (ι → ZMod N) ι) =
      linkMap (fun i ↦ (Pi.single i 1 : ι → ZMod N)) (MulAction.toPerm g) g.right.right
        (fun i ↦ g.right.left (g.right.right i)) ⟨ZMod.torusCast N c.site, c.dir⟩ := by
  have hc : ZMod.torusCast N (g • c.site) = g • ZMod.torusCast N c.site := by
    funext i
    exact (congrFun (AffineSignedPerm.smul_intCast g c.site) i).symm
  rw [linkMap_apply, linkMap_apply]
  unfold edgeLink
  split_ifs
  · simp only [MulAction.toPerm_apply, hc]
  · simp only [MulAction.toPerm_apply, map_sub, hc, ZMod.torusCast_single]

/-- **The signed bond law in the limit** (YM3 L43168–43171, "Pass to the limit in (II-129-74)"):
let `F_a` be functionals of the logarithmic fields of the tori `(ℤ/N_a)^ι`, analytic at `0` and
invariant near `0` under every lattice isometry (`latticeIsometryCLM`), and let `K` be the pointwise
limit along a filter of the colour-averaged real Hessians
`(#κ)⁻¹ ∑_k Re Π_{F_a}(pr c, t_k; pr c', t_k)` (`pr` the reduction `ℤ^ι → (ℤ/N_a)^ι`). Then
`K(g c, g c') = ς_g(c) ς_g(c') K(c, c')` for every lattice isometry `g` of `ℤ^ι`, `g c` the
positive representative of the image bond (`linkMap`) and `ς_g(c)` its orientation sign. -/
theorem signedBondLaw_of_tendsto {κ : Type*} [Fintype κ] (t : κ → A) {α : Type*} {l : Filter α}
    [l.NeBot] (N : α → ℕ) [∀ a, NeZero (N a)]
    (F : (a : α) → (LatticeLink (ι → ZMod (N a)) ι → A) → ℂ) (hF : ∀ a, AnalyticAt ℂ (F a) 0)
    (hinv : ∀ a (g : AffineSignedPerm ι), ∀ᶠ Z in 𝓝 (0 : LatticeLink (ι → ZMod (N a)) ι → A),
      F a (latticeIsometryCLM (ZMod (N a)) A g Z) = F a Z)
    {K : LatticeLink (ι → ℤ) ι → LatticeLink (ι → ℤ) ι → ℝ}
    (hlim : ∀ c c' : LatticeLink (ι → ℤ) ι, Tendsto (fun a ↦ (Fintype.card κ : ℝ)⁻¹ *
      ∑ k, (polarization (F a) ⟨ZMod.torusCast (N a) c.site, c.dir⟩ (t k)
        ⟨ZMod.torusCast (N a) c'.site, c'.dir⟩ (t k)).re) l (𝓝 (K c c')))
    (g : AffineSignedPerm ι) (c c' : LatticeLink (ι → ℤ) ι) :
    K (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
        (fun i ↦ g.right.left (g.right.right i)) c)
      (linkMap (fun i ↦ (Pi.single i 1 : ι → ℤ)) (MulAction.toPerm g) g.right.right
        (fun i ↦ g.right.left (g.right.right i)) c') =
      ((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
        ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ) * K c c' := by
  have hre : ∀ z : ℂ, (((g.right.left (g.right.right c.dir) : ℤ) : ℂ) *
      ((g.right.left (g.right.right c'.dir) : ℤ) : ℂ) * z).re =
        ((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
          ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ) * z.re := fun z ↦ by
    simp [Complex.mul_re]
  refine tendsto_nhds_unique (hlim _ _) (((hlim c c').const_mul
    (((g.right.left (g.right.right c.dir) : ℤ) : ℝ) *
      ((g.right.left (g.right.right c'.dir) : ℤ) : ℝ))).congr fun a ↦ ?_)
  rw [torusLink_linkMap, torusLink_linkMap]
  simp only [polarization_linkMap_of_eventually (hF a) g (hinv a g), hre, ← Finset.mul_sum]
  ring

end LatticeGauge
