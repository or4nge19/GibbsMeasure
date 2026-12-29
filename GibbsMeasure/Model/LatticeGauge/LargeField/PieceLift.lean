/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.PieceLocal
public import Mathlib.Tactic.Module

/-!
# The lifted local factors of the regular parametrix and the chain factors

`YM3/YM3_main.tex` @5d883a6 (YM3), subsec:regular-cutoff (L21734–21762), subsec:regular-parametrix
(L21928–21953, eq:regular-lifted-remainder) and the proof of prop:local-multiplier-trees
(L30886–30934). The local system of a piece `κ` is `localFifthSystem` (its local sequence, the
local multiplier `𝗃^κ`, the ambient region `Ω₀`), its inverse `𝔼_κ = pieceInverse`; restriction
to a piece and zero extension from it are `pieceRestrict`, `pieceExtend` (the common indices with
base point in `κ^{[5/6]}`, L21941–21953).

* `regionCutoffSlope`, `regionCutoffCurvature`: the slope `k(b) = ξ⁻¹ (h(b₊) - h(b₋))` of a cutoff
  on the inner bonds and its curvature `𝖼^h(x) = ξ⁻¹ ∑_ν (k_ν(x) - k_ν(x - ξ e_ν))` on the sites
  (L21734–21743, a missing bond contributing zero);
* `regionForcingCutoff`: `h ⋆ g` (eq:regular-forcing-cutoff) of a region sequence;
  `regionCutoffCommutator`: `ℂ_h` (eq:regular-cutoff-fifth-slot) of its fifth system;
* `regionLaplacian_smul_sub_smul` (matrix level) and `regionLaplacian_cutoff` (at
  `backgroundSystemIn`): eq:regular-laplacian-cutoff `[Δ°, h] f = Dᵀ X^{h[f]} + 𝖼^h f`
  (L21746–21750), "including at the boundary"; `lie_fifthSystem_regionBaseMul`: the first
  identity `[𝕂, h] = ι ℂ_h` of eq:regular-cutoff-bound (L21772) on every region, in particular on
  the local system of a piece (`localFifthSystem` is the fifth system of `backgroundSystemIn` of
  the local sequence);
* `pieceParametrixTerm`: `h̃_κ 𝔼_κ θ_κ` on the original system space (`Par = ∑_κ h̃_κ 𝔼_κ θ_κ`,
  L22055–22057);
* `pieceRemainder`: `R_κ = -[𝕂_κ, h̃_κ] 𝔼_κ θ_κ` (L21933–21935);
* `pieceForcingLift`: `T_κ g = h̃_κ 𝔼_κ ι_κ (θ_κ ⋆ (g|_κ))` (eq:regular-lifted-remainder);
* `pieceRemainderSharp`: `R♯_κ g = -ℂ_{h̃_κ} 𝔼_κ ι_κ (θ_κ ⋆ (g|_κ))` (eq:regular-lifted-remainder);
* `pieceChainFactor`: `E_ϖ = h̃_{κ₀} 𝔼_{κ₀} θ_{κ₀} R_{κ₁} ⋯ R_{κ_m}` (L30929–30934), the parametrix
  walk product `Parametrix.walkProd` at the global row multiplier `𝗃` (each local system reads
  `𝗃^κ`, its restriction).

Readings (labelled): the cutoffs act on the local system at its base points (`regionBaseMul` of the
local sequence; L21724–21725); the ambient region of every local system is `Ω₀` (as in
`localFifthSystem`, L30879–30882); the multiplier of a factor is the restriction of one global
row field (L31169–31171: "The trunk factors are evaluated at the local `𝗃⁰` on all their row
supports, and zero elsewhere").

Not here (Divergences row YM3-STEP-PROGRAMME [LOCAL-TREES]): lem:piece-geometry (that the common
indices are all the local indices in `κ^{[5/6]}`, hence `R_κ ι = ι R♯_κ` and
`h̃_κ 𝔼_κ θ_κ ι = T_κ`, eq:regular-lift-identities), lem:regular-local-inverse (existence of
`𝔼_κ`), lem:regular-remainder and the bounds of lem:regular-cutoff.
-/

@[expose] public section

open Finset Parametrix

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {L N K 𝔐 : ℕ} [NeZero L] [NeZero N]
  {n : Type*} [Fintype n] [DecidableEq n]

section Generic

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- **The parametrix term of a local system** `ext ∘ h ∘ K⁻¹ ∘ θ ∘ res` (YM3 L22055–22057,
`h̃_κ 𝔼_κ θ_κ`): restriction `res` to the local system, the input cutoff `θ`, the local inverse
`K⁻¹ = Ring.inverse K`, the output cutoff `h`, the zero extension `ext`. -/
noncomputable def localParametrixTerm (res : V →ₗ[ℂ] W) (θ h K : Module.End ℂ W)
    (ext : W →ₗ[ℂ] V) : Module.End ℂ V :=
  ext ∘ₗ h ∘ₗ Ring.inverse K ∘ₗ θ ∘ₗ res

/-- **The remainder of a local system** `-(ext ∘ ⁅K, h⁆ ∘ K⁻¹ ∘ θ ∘ res)` (YM3 L21933–21936,
`R_κ = -[𝕂_κ, h̃_κ] 𝔼_κ θ_κ`). -/
noncomputable def localRemainder (res : V →ₗ[ℂ] W) (θ h K : Module.End ℂ W) (ext : W →ₗ[ℂ] V) :
    Module.End ℂ V :=
  -(ext ∘ₗ ⁅K, h⁆ ∘ₗ Ring.inverse K ∘ₗ θ ∘ₗ res)

/-- **The parametrix identity of a local system** (the first line of
eq:regular-parametrix-identity, L22062–22064, before extension): on a unit `K`,
`K ∘ h ∘ K⁻¹ ∘ θ = h ∘ θ + ⁅K, h⁆ ∘ K⁻¹ ∘ θ`. -/
theorem comp_localParametrix_eq {K : Module.End ℂ W} (hK : IsUnit K) (θ h : Module.End ℂ W) :
    K * (h * (Ring.inverse K * θ)) = h * θ + ⁅K, h⁆ * (Ring.inverse K * θ) := by
  rw [Ring.lie_def, sub_mul, mul_assoc h K, ← mul_assoc K (Ring.inverse K) θ,
    Ring.mul_inverse_cancel K hK, one_mul, mul_assoc K h]
  abel

end Generic

section LaplacianCutoff

omit [LinearOrder ι] in
open Classical in
/-- **eq:regular-laplacian-cutoff at the matrix level** (YM3 L21733–21750: "Direct expansion of
(I-63-28) gives, including at the boundary"): at a site `x` of `Y`, for a function `C` on the
sites, `Δ°(C F)(x) - C(x) Δ° F(x) = Dᵀ X (x) + 𝖼(x) F(x)` with
`X(l) = k(l) (F(l₋) + Ad 𝐔(l) F(l₊))`, `k(l) = ξ⁻¹ (C(l₊) - C(l₋))` (read by `Dᵀ` only at the
inner links) and
`𝖼(x) = ξ⁻¹ ∑_μ (k⟨x, μ⟩ - k⟨x - e_μ, μ⟩)`, the slope of a link that is not inner omitted. -/
theorem regionLaplacian_smul_sub_smul {X : Type*} [AddCommGroup X] (e : ι → X) (Y : Set X)
    (ξ : ℝ) (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) (C : X → ℂ) (F : X → Matrix n n ℂ) {x : X}
    (hx : x ∈ Y) :
    regionLaplacian e Y ξ U (fun z ↦ C z • F z) x - C x • regionLaplacian e Y ξ U F x =
      regionDivergence e Y ξ U (fun l ↦ (((ξ⁻¹ : ℝ) : ℂ) * (C (l.site + e l.dir) - C l.site)) •
        (F l.site + (U l : Matrix n n ℂ) * F (l.site + e l.dir) * (↑(U l)⁻¹ : Matrix n n ℂ))) x +
      (((ξ⁻¹ : ℝ) : ℂ) * ∑ μ, ((if IsInnerLink e Y ⟨x, μ⟩ then
          ((ξ⁻¹ : ℝ) : ℂ) * (C (x + e μ) - C x) else 0) -
        if IsInnerLink e Y ⟨x - e μ, μ⟩ then
          ((ξ⁻¹ : ℝ) : ℂ) * (C (x - e μ + e μ) - C (x - e μ)) else 0)) • F x := by
  have h1 (μ : ι) : IsInnerLink e Y ⟨x, μ⟩ ↔ x + e μ ∈ Y := ⟨And.right, fun h ↦ ⟨hx, h⟩⟩
  have h2 (μ : ι) : IsInnerLink e Y ⟨x - e μ, μ⟩ ↔ x - e μ ∈ Y :=
    ⟨And.left, fun h ↦ ⟨h, by simpa using hx⟩⟩
  have hconj (V : (Matrix n n ℂ)ˣ) (c : ℂ) (A B : Matrix n n ℂ) :
      ((V⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) *
          (c • (A + (V : Matrix n n ℂ) * B * ((V⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ))) *
            (V : Matrix n n ℂ) =
        c • (((V⁻¹ : (Matrix n n ℂ)ˣ) : Matrix n n ℂ) * A * (V : Matrix n n ℂ) + B) := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one, Units.inv_mul_cancel_left]
  have ha : (((ξ ^ 2)⁻¹ : ℝ) : ℂ) = ((ξ⁻¹ : ℝ) : ℂ) * ((ξ⁻¹ : ℝ) : ℂ) := by
    push_cast
    ring
  set a : ℂ := ((ξ⁻¹ : ℝ) : ℂ) with ha'
  set T : ι → Matrix n n ℂ := fun ν ↦ (a * a) •
    ((if x + e ν ∈ Y then (C x - C (x + e ν)) •
        ((U ⟨x, ν⟩ : Matrix n n ℂ) * F (x + e ν) * (↑(U ⟨x, ν⟩)⁻¹ : Matrix n n ℂ)) else 0) +
      if x - e ν ∈ Y then (C x - C (x - e ν)) •
        ((↑(U ⟨x - e ν, ν⟩)⁻¹ : Matrix n n ℂ) * F (x - e ν) * (U ⟨x - e ν, ν⟩ : Matrix n n ℂ))
      else 0) with hT
  have hL : regionLaplacian e Y ξ U (fun z ↦ C z • F z) x - C x • regionLaplacian e Y ξ U F x =
      ∑ ν, T ν := by
    simp only [regionLaplacian, hx, ↓reduceIte, Matrix.mul_smul, Matrix.smul_mul]
    rw [← Complex.coe_smul, ← Complex.coe_smul, ha, ← Nat.cast_smul_eq_nsmul ℂ,
      ← Nat.cast_smul_eq_nsmul ℂ]
    have key : ∀ (S S' : Matrix n n ℂ),
        (a * a) • (((2 * Fintype.card ι : ℕ) : ℂ) • C x • F x - S') -
          C x • ((a * a) • (((2 * Fintype.card ι : ℕ) : ℂ) • F x - S)) =
        (a * a) • (C x • S - S') := fun S S' ↦ by module
    rw [key, Finset.smul_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [hT]
    split_ifs <;> module
  have hR : regionDivergence e Y ξ U (fun l ↦ (a * (C (l.site + e l.dir) - C l.site)) •
        (F l.site + (U l : Matrix n n ℂ) * F (l.site + e l.dir) * (↑(U l)⁻¹ : Matrix n n ℂ))) x +
      (a * ∑ μ, ((if IsInnerLink e Y ⟨x, μ⟩ then a * (C (x + e μ) - C x) else 0) -
        if IsInnerLink e Y ⟨x - e μ, μ⟩ then a * (C (x - e μ + e μ) - C (x - e μ)) else 0)) •
          F x = ∑ ν, T ν := by
    simp only [regionDivergence, hx, ↓reduceIte, h1, h2, sub_add_cancel]
    rw [← Complex.coe_smul, ← ha', Finset.mul_sum, Finset.sum_smul, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    simp only [hT, hconj]
    split_ifs <;> module
  exact hL.trans hR.symm

omit [LinearOrder ι] in
/-- `Dᵀ` reads a bond field only at the inner links. -/
theorem regionDivergence_congr {X : Type*} [AddCommGroup X] (e : ι → X) (Y : Set X) (ξ : ℝ)
    (U : LatticeLink X ι → (Matrix n n ℂ)ˣ) {A A' : LatticeLink X ι → Matrix n n ℂ}
    (hA : ∀ l, IsInnerLink e Y l → A l = A' l) (x : X) :
    regionDivergence e Y ξ U A x = regionDivergence e Y ξ U A' x := by
  classical
  unfold regionDivergence
  refine ite_congr rfl (fun _ ↦ congrArg _ (Finset.sum_congr rfl fun μ _ ↦ ?_)) fun _ ↦ rfl
  exact congrArg₂ _ (ite_congr rfl (fun h ↦ by rw [hA _ h]) fun _ ↦ rfl)
    (ite_congr rfl (fun h ↦ hA _ h) fun _ ↦ rfl)

end LaplacianCutoff

section Region

variable (L N K)

/-- **The slope of a cutoff on the inner bonds** `k(b) = ξ⁻¹ (h(b₊) - h(b₋))` (YM3 L21734–21736:
`k_ν(x) = ξ⁻¹ (h(x̂ + ξ e_ν) - h(x̂))` at the bond `b = ⟨x, ν⟩`, `ξ = L^{-K}` the bare spacing),
`h` at the doubled base points of the end sites. -/
noncomputable def regionCutoffSlope (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (h : (ι → ZMod (2 * towerSize L N K)) → ℝ) (b : ↥(innerBonds (Pi.single · 1) (Ω 0))) : ℂ :=
  (((levelSpacing L K)⁻¹ : ℝ) : ℂ) *
    ((h (siteBase2 L N K (b.1.site + Pi.single b.1.dir 1)) : ℂ) - h (siteBase2 L N K b.1.site))

/-- **The curvature of a cutoff on the sites** `𝖼^h(x) = ξ⁻¹ ∑_ν (k_ν(x) - k_ν(x - ξ e_ν))`
(YM3 L21740–21743, "with the same convention for a missing previous index"): the slope of a link
`⟨x, ν⟩` or `⟨x - e_ν, ν⟩` that is not an inner bond is `0`. -/
noncomputable def regionCutoffCurvature (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (h : (ι → ZMod (2 * towerSize L N K)) → ℝ) (x : ↥(Ω 0)) : ℂ :=
  (((levelSpacing L K)⁻¹ : ℝ) : ℂ) * ∑ ν, ((if hb : (⟨x.1, ν⟩ : LatticeLink _ ι) ∈
      innerBonds (Pi.single · 1) (Ω 0) then regionCutoffSlope L N K Ω h ⟨_, hb⟩ else 0) -
    if hb : (⟨x.1 - Pi.single ν 1, ν⟩ : LatticeLink _ ι) ∈ innerBonds (Pi.single · 1) (Ω 0) then
      regionCutoffSlope L N K Ω h ⟨_, hb⟩ else 0)

open Classical in
/-- The slope of a cutoff at a link, `0` off the inner bonds (the convention of L21739). -/
theorem regionCutoffSlope_dite (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (h : (ι → ZMod (2 * towerSize L N K)) → ℝ) (l : LatticeLink (ι → ZMod (towerSize L N K)) ι) :
    (if hb : l ∈ innerBonds (Pi.single · 1) (Ω 0) then regionCutoffSlope L N K Ω h ⟨l, hb⟩
      else 0) =
    if IsInnerLink (Pi.single · 1) (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) l then
      (((levelSpacing L K)⁻¹ : ℝ) : ℂ) * ((h (siteBase2 L N K (l.site + Pi.single l.dir 1)) : ℂ) -
        h (siteBase2 L N K l.site)) else 0 := by
  by_cases hb : l ∈ innerBonds (Pi.single · 1) (Ω 0)
  · have hI := (mem_innerBonds _).1 hb
    simp only [hb, hI, ↓reduceDIte, ↓reduceIte, regionCutoffSlope]
  · have hI : ¬ IsInnerLink (Pi.single · 1) (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) l :=
      fun hI ↦ hb ((mem_innerBonds _).2 hI)
    simp only [hb, hI, ↓reduceDIte, ↓reduceIte]

/-- **The lifted forcing cutoff of a region sequence** `h ⋆ g` (eq:regular-forcing-cutoff, YM3
L21900–21905) in the background system of `Ω` with ambient region `amb` at the pair `P`, `h` at
the base points. -/
noncomputable def regionForcingCutoff (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (amb : Finset (ι → ZMod (towerSize L N K))) (P : Pair ι n (BareSite ι L N K))
    (h : (ι → ZMod (2 * towerSize L N K)) → ℝ) :
    Module.End ℂ (RegionFifthSpace n L N K Ω ×
      (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)) :=
  (backgroundSystemIn L N K Ω amb P).forcingCutoff
    (fun x ↦ (h (siteBase2 L N K x.1) : ℂ)) (fun b ↦ (h (bondBase2 L N K b.1) : ℂ))
    (fun y ↦ (h (topBase2 L N K y.1 y.2.1) : ℂ)) (fun c ↦ (h (rowBase2 L N K c.1 c.2.1) : ℂ))

/-- **The cutoff commutator of a region sequence** `ℂ_h` (YM3 L21751–21762,
eq:regular-cutoff-fifth-slot) of the fifth system of the background system of `Ω` with ambient
region `amb` at the pair `P` and the row multiplier `j`, with the region's slope and curvature of
the cutoff. -/
noncomputable def regionCutoffCommutator (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (amb : Finset (ι → ZMod (towerSize L N K))) (P : Pair ι n (BareSite ι L N K))
    (j : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (h : (ι → ZMod (2 * towerSize L N K)) → ℝ) :
    RegionFifthSpace n L N K Ω →ₗ[ℂ] RegionFifthSpace n L N K Ω ×
      (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n) :=
  (backgroundSystemIn L N K Ω amb P).cutoffCommutator
    (fun x ↦ (h (siteBase2 L N K x.1) : ℂ)) (fun b ↦ (h (bondBase2 L N K b.1) : ℂ))
    (fun y ↦ (h (topBase2 L N K y.1 y.2.1) : ℂ)) (fun c ↦ (h (rowBase2 L N K c.1 c.2.1) : ℂ))
    (bondStartOp n (Pi.single · 1) (Ω 0)) (bondEndOp (Pi.single · 1) (Ω 0) P.1) j
    (regionCutoffSlope L N K Ω h) (regionCutoffCurvature L N K Ω h)

/-- **eq:regular-laplacian-cutoff at the region** (YM3 L21746–21750,
`[Δ°, h] f = ∑_ν ∇_νᵀ X^{h[f]}_ν + 𝖼^h f`): in the background system of `Ω` with ambient region
`amb` at the pair `P`, for a real cutoff `h` at the site base points, `Δ°(h f) - h Δ° f =
Dᵀ (k ⊙ (f₋ + f₊)) + 𝖼^h f`, `k = regionCutoffSlope`, `𝖼^h = regionCutoffCurvature`,
`f₋ = bondStartOp f`, `f₊ = bondEndOp f` (`X^{h[f]}_ν(x) = k_ν(x) (𝖴_ν(x) f(x + ξ e_ν) + f(x))`). -/
theorem regionLaplacian_cutoff (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (amb : Finset (ι → ZMod (towerSize L N K))) (P : Pair ι n (BareSite ι L N K))
    (h : (ι → ZMod (2 * towerSize L N K)) → ℝ) (f : ↥(Ω 0) → tracelessSubmodule n) :
    (backgroundSystemIn L N K Ω amb P).laplacian
        (weightMul n (fun x : ↥(Ω 0) ↦ (h (siteBase2 L N K x.1) : ℂ)) f) -
      weightMul n (fun x : ↥(Ω 0) ↦ (h (siteBase2 L N K x.1) : ℂ))
        ((backgroundSystemIn L N K Ω amb P).laplacian f) =
    (backgroundSystemIn L N K Ω amb P).gradientTranspose
        (weightMul n (regionCutoffSlope L N K Ω h)
          ((bondStartOp n (Pi.single · 1) (Ω 0) + bondEndOp (Pi.single · 1) (Ω 0) P.1) f)) +
      weightMul n (regionCutoffCurvature L N K Ω h) f := by
  classical
  have hlap : (backgroundSystemIn L N K Ω amb P).laplacian =
      regionLaplacianOp (Pi.single · 1) (Ω 0) (levelSpacing L K) P.1 := rfl
  have hgt : (backgroundSystemIn L N K Ω amb P).gradientTranspose =
      pairingTranspose (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
        (fun _ ↦ levelSpacing L K ^ Fintype.card ι)
        (regionGradientOp (Pi.single · 1) (Ω 0) (levelSpacing L K) P.1) := rfl
  have hw : levelSpacing L K ^ Fintype.card ι ≠ 0 :=
    pow_ne_zero _ (levelSpacing_pos (Nat.pos_of_ne_zero (NeZero.ne L)) K).ne'
  have hCF : (fun z ↦ if hz : z ∈ Ω 0 then
      ((weightMul n (fun x : ↥(Ω 0) ↦ (h (siteBase2 L N K x.1) : ℂ)) f ⟨z, hz⟩ :
        tracelessSubmodule n) : Matrix n n ℂ) else 0) = fun z ↦
      (h (siteBase2 L N K z) : ℂ) • (if hz : z ∈ Ω 0 then (f ⟨z, hz⟩ : Matrix n n ℂ) else 0) := by
    funext z
    by_cases hz : z ∈ Ω 0 <;> simp [hz]
  funext x
  refine Subtype.ext ?_
  have hx : x.1 ∈ (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) := Finset.mem_coe.2 x.2
  have hFx : (if hz : x.1 ∈ Ω 0 then (f ⟨x.1, hz⟩ : Matrix n n ℂ) else 0) = f x := by
    simp [x.2]
  have hG (l : LatticeLink (ι → ZMod (towerSize L N K)) ι)
      (hl : IsInnerLink (Pi.single · 1) (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) l) :
      (innerExtend n (Pi.single · 1) (Ω 0) (weightMul n (regionCutoffSlope L N K Ω h)
          ((bondStartOp n (Pi.single · 1) (Ω 0) + bondEndOp (Pi.single · 1) (Ω 0) P.1) f)) l :
        Matrix n n ℂ) =
      ((((levelSpacing L K)⁻¹ : ℝ) : ℂ) * ((h (siteBase2 L N K (l.site + Pi.single l.dir 1)) : ℂ) -
          h (siteBase2 L N K l.site))) •
        ((if hz : l.site ∈ Ω 0 then (f ⟨l.site, hz⟩ : Matrix n n ℂ) else 0) +
          (P.1 l : Matrix n n ℂ) * (if hz : l.site + Pi.single l.dir 1 ∈ Ω 0 then
            (f ⟨l.site + Pi.single l.dir 1, hz⟩ : Matrix n n ℂ) else 0) *
              (↑(P.1 l)⁻¹ : Matrix n n ℂ)) := by
    have hb : l ∈ innerBonds (Pi.single · 1) (Ω 0) := (mem_innerBonds _).2 hl
    have h1 : l.site ∈ Ω 0 := Finset.mem_coe.1 hl.1
    have h2 : l.site + Pi.single l.dir 1 ∈ Ω 0 := Finset.mem_coe.1 hl.2
    simp [innerExtend, hb, h1, h2, bondStartOp, bondEndOp, innerBondStart, innerBondEnd,
      coe_tracelessConj_apply, regionCutoffSlope, Matrix.mul_assoc]
  calc _ = regionLaplacian (Pi.single · 1) (↑(Ω 0) : Set (ι → ZMod (towerSize L N K)))
          (levelSpacing L K) P.1 (fun z ↦ (h (siteBase2 L N K z) : ℂ) •
            (if hz : z ∈ Ω 0 then (f ⟨z, hz⟩ : Matrix n n ℂ) else 0)) x.1 -
        (h (siteBase2 L N K x.1) : ℂ) • regionLaplacian (Pi.single · 1)
          (↑(Ω 0) : Set (ι → ZMod (towerSize L N K))) (levelSpacing L K) P.1
          (fun z ↦ if hz : z ∈ Ω 0 then (f ⟨z, hz⟩ : Matrix n n ℂ) else 0) x.1 := by
        rw [Pi.sub_apply, Submodule.coe_sub, weightMul_apply, Submodule.coe_smul, hlap,
          coe_regionLaplacianOp_apply, coe_regionLaplacianOp_apply, hCF]
    _ = _ := regionLaplacian_smul_sub_smul (Pi.single · 1) _ (levelSpacing L K) P.1
          (fun z ↦ (h (siteBase2 L N K z) : ℂ))
          (fun z ↦ if hz : z ∈ Ω 0 then (f ⟨z, hz⟩ : Matrix n n ℂ) else 0) hx
    _ = _ := by
        rw [Pi.add_apply, Submodule.coe_add, weightMul_apply, Submodule.coe_smul]
        rw [hgt]
        rw [coe_pairingTranspose_regionGradientOp_apply (Pi.single · 1) (Ω 0) (levelSpacing L K)
          P.1 hw]
        refine congrArg₂ (· + ·)
          (regionDivergence_congr _ _ _ _ (fun l hl ↦ hG l hl) _).symm
          (congrArg₂ (· • ·) ?_ hFx)
        simp only [regionCutoffCurvature, regionCutoffSlope_dite]

/-- **`[𝕂, h] = ι ℂ_h` on a region** (lem:regular-cutoff, eq:regular-cutoff-bound, first identity,
YM3 L21772–21774) for the fifth system of the background system of `Ω` with ambient region `amb`
at the pair `P` and the row multiplier `j`, the cutoff `h` at the base points (`regionBaseMul`):
`BackgroundSystem.lie_fifthSystem_fifthMul` at eq:regular-laplacian-cutoff of the region. -/
theorem lie_fifthSystem_regionBaseMul (Ω : ℕ → Finset (ι → ZMod (towerSize L N K)))
    (amb : Finset (ι → ZMod (towerSize L N K))) (P : Pair ι n (BareSite ι L N K))
    (j : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)
    (h : (ι → ZMod (2 * towerSize L N K)) → ℝ) :
    ⁅(backgroundSystemIn L N K Ω amb P).fifthSystem (bondStartOp n (Pi.single · 1) (Ω 0))
        (bondEndOp (Pi.single · 1) (Ω 0) P.1) j, regionBaseMul L N K Ω h⁆ =
      (backgroundSystemIn L N K Ω amb P).forcingInjection ∘ₗ
        regionCutoffCommutator L N K Ω amb P j h :=
  BackgroundSystem.lie_fifthSystem_fifthMul _ _ _ _ _ _ _ _ _ _
    (regionLaplacian_cutoff L N K Ω amb P h)

end Region

section Piece

variable (χ : ℝ → ℝ) (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))) (t 𝔐d : ℕ)
  (P : Pair ι n (BareSite ι L N K)) (j : RowIndex (reducedRows L N K Ω) → tracelessSubmodule n)

/-- **The parametrix term of a piece** `h̃_κ 𝔼_κ θ_κ` on the original system space (YM3
L22055–22057, `Par = ∑_κ h̃_κ 𝔼_κ θ_κ`): restriction to the piece, multiplication by `θ_κ`, the
local inverse `𝔼_κ`, multiplication by `h̃_κ`, zero extension. -/
noncomputable def pieceParametrixTerm (κ : CubeLabel ι L N K 𝔐) :
    Module.End ℂ (RegionFifthSpace n L N K Ω) :=
  localParametrixTerm (pieceRestrict n Ω t 𝔐d κ)
    (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (piecePartition χ Ω t κ))
    (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (pieceCutoff χ κ))
    (localFifthSystem Ω t 𝔐d κ P j) (pieceExtend n Ω t 𝔐d κ)

/-- **The local remainder** `R_κ = -[𝕂_κ, h̃_κ] 𝔼_κ θ_κ` on the original system space (YM3
L21933–21936; "Restrictions and zero extensions use the common indices in the enlarged pieces"),
`[𝕂_κ, h̃_κ] = ⁅𝕂_κ, h̃_κ⁆` in the local system. -/
noncomputable def pieceRemainder (κ : CubeLabel ι L N K 𝔐) :
    Module.End ℂ (RegionFifthSpace n L N K Ω) :=
  localRemainder (pieceRestrict n Ω t 𝔐d κ)
    (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (piecePartition χ Ω t κ))
    (regionBaseMul L N K (localSequence Ω t 𝔐d κ) (pieceCutoff χ κ))
    (localFifthSystem Ω t 𝔐d κ P j) (pieceExtend n Ω t 𝔐d κ)

/-- **The lifted output map** `T_κ g = h̃_κ 𝔼_κ ι_κ (θ_κ ⋆ (g|_κ))` (eq:regular-lifted-remainder,
YM3 L21945–21951), the output extended by zero. -/
noncomputable def pieceForcingLift (κ : CubeLabel ι L N K 𝔐) :
    (RegionFifthSpace n L N K Ω × (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n))
      →ₗ[ℂ] RegionFifthSpace n L N K Ω :=
  pieceExtend n Ω t 𝔐d κ ∘ₗ regionBaseMul L N K (localSequence Ω t 𝔐d κ) (pieceCutoff χ κ) ∘ₗ
    pieceInverse Ω t 𝔐d κ P j ∘ₗ
      (backgroundSystemIn L N K (localSequence Ω t 𝔐d κ) (Ω 0) P).forcingInjection ∘ₗ
        regionForcingCutoff L N K (localSequence Ω t 𝔐d κ) (Ω 0) P (piecePartition χ Ω t κ) ∘ₗ
          regionForcingTransfer (n := n) L N K Ω (localSequence Ω t 𝔐d κ) (κ.MemFracEnlarge 5 6)

/-- **The lifted remainder** `R♯_κ g = -ℂ_{h̃_κ} 𝔼_κ ι_κ (θ_κ ⋆ (g|_κ))`
(eq:regular-lifted-remainder, YM3 L21945–21951), the output forcing extended by zero. -/
noncomputable def pieceRemainderSharp (κ : CubeLabel ι L N K 𝔐) :
    Module.End ℂ
      (RegionFifthSpace n L N K Ω × (↥(innerBonds (Pi.single · 1) (Ω 0)) → tracelessSubmodule n)) :=
  -(regionForcingTransfer (n := n) L N K (localSequence Ω t 𝔐d κ) Ω (κ.MemFracEnlarge 5 6) ∘ₗ
    regionCutoffCommutator L N K (localSequence Ω t 𝔐d κ) (Ω 0) P (localMultiplier Ω t 𝔐d κ j)
      (pieceCutoff χ κ) ∘ₗ
    pieceInverse Ω t 𝔐d κ P j ∘ₗ
      (backgroundSystemIn L N K (localSequence Ω t 𝔐d κ) (Ω 0) P).forcingInjection ∘ₗ
        regionForcingCutoff L N K (localSequence Ω t 𝔐d κ) (Ω 0) P (piecePartition χ Ω t κ) ∘ₗ
          regionForcingTransfer (n := n) L N K Ω (localSequence Ω t 𝔐d κ) (κ.MemFracEnlarge 5 6))

/-- **The chain factor** `E_ϖ = h̃_{κ₀} 𝔼_{κ₀} θ_{κ₀} R_{κ₁} ⋯ R_{κ_m}` (YM3 L30929–30934) of a
chain `ϖ = (κ₀, …, κ_m)`, `|ϖ| = m`: the parametrix walk product `Parametrix.walkProd` of the
parametrix terms and the local remainders, at the row multiplier `j`. -/
noncomputable def pieceChainFactor (ϖ : (m : ℕ) × (Fin (m + 1) → CubeLabel ι L N K 𝔐)) :
    Module.End ℂ (RegionFifthSpace n L N K Ω) :=
  walkProd (pieceParametrixTerm χ Ω t 𝔐d P j) (pieceRemainder χ Ω t 𝔐d P j) ϖ.2

/-- **A one-piece chain** has the factor `h̃_κ 𝔼_κ θ_κ`. -/
theorem pieceChainFactor_single (κ : CubeLabel ι L N K 𝔐) :
    pieceChainFactor χ Ω t 𝔐d P j ⟨0, fun _ ↦ κ⟩ = pieceParametrixTerm χ Ω t 𝔐d P j κ :=
  walkProd_zero _ _ _

end Piece

end LatticeGauge.LargeField
