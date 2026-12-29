/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLayeredChart
public import GibbsMeasure.Model.LatticeGauge.LargeField.TowerLinearizingMap

/-!
# The print's norm of CMP 102b (152) and the layered ball; the range of the (0.4) chart

At the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed.
T. Bałaban, CMP 102 (1985) 277 (CMP 102b), the extract `balaban1985-3/sections` (not a scan),
F.md:59–65, (152), PDF p. 301: "`L^jη|A|`, `(L^jη)²|∇^ηA|`, `(L^jη)³|∂^{η*}∂^ηA|`,
`(L^jη)³|Δ^ηA| < 9dL²B₁Mε₀` on `Ω′_j`"; F.md:85–89, (157), PDF p. 302: "we make the change of
variables `A = A′ − HD(A′)`. The configuration `A′` satisfies (152) with 36 instead of 9 on the
right-hand side".

* `norm_ofFun_layerCurlScaling_le_two_mul`: the first two entries of the print's norm (152) in the
  carrier's units (`Z = ηA`: `‖Z(l)‖ ≤ s ℓ(l₋)⁻¹`, the first differences `≤ s ℓ(x)⁻²`) put `Z` in
  the layered curl-aware ball of radius `2 s` (`layerCurlScaling`).
* `norm_le_and_norm_curlC_le_of_norm_ofFun_layerCurlScaling_le`: the converse for the field and
  the curl (not for the first differences).
* `exists_unique_sub_linearizingMap_eq_of_norm_sub_le_structureNewCoordC`: the range of the change
  of variables of the (0.4) chart on fields with the first two entries of (152): every such `A₀`
  of size `s` with `2 s < 9 c`, `c ≤ c₀`, is `A′ − H D(A′)` for exactly one `A′` in the layered
  ball of radius `36 c`.

WEAKER THAN THE PRINT, said first: the ball is the curl-aware layered ball (the curl in place of
the full first differences; the converse direction does not bound the differences); the constant
`2` is the carrier's; a link carries the scale of its base point (the print: either end-point,
CMP 99a A.md:27); the chart is the (0.4) chart (`structureNewCoordC contourFamily`, CMP 109 (0.4),
the new average of CMP 98 (89)–(91) built on it), with `Ω₀` the domain of a domain sequence of the
tower; `c₀` depends on `d`, `L` and the algebra. The range statement does NOT produce the
critical configuration: that `U′_k` has a logarithm `A₀` in the Landau gauge with the bounds (152)
is CMP 99a Theorem 2 at the cube (102b F.md:59–65), owed; nor does it show that `A′` is a
minimum of `𝔉` (F.md:91, "The image of `U′_k` is a minimum of `𝔉(A′)`").
-/

@[expose] public section

open Complex Metric

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι] {L : ℕ} [NeZero L]

/-- **The first two entries of the print's norm (152) bound the layered curl-aware norm** (CMP 102b
(152), F.md:59–65, PDF p. 301, in the units `Z = ηA`, `ℓ = L^{j}` the layer scale). At the flat
background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. WEAKER THAN THE
PRINT, said first: a link carries the scale of its base point; the constant `2` is the carrier's.
If `‖Z(l)‖ ≤ s ℓ(l₋)⁻¹` on every link and `‖Z(x + e_μ, ν) - Z(x, ν)‖ ≤ s ℓ(x)⁻²` for every site
and directions, then `Z` lies in the layered curl-aware ball (`layerCurlScaling`) of radius `2 s`:
the curl of a plaquette is the difference of two first differences at its base site. -/
theorem norm_ofFun_layerCurlScaling_le_two_mul {N K : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {s : ℝ} (hs : 0 ≤ s)
    (hZ : ∀ l, ‖Z l‖ ≤ s * (Multiscale.layerScale L K Ω l.site)⁻¹)
    (hdZ : ∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
      ‖Z ⟨x + Pi.single μ 1, ν⟩ - Z ⟨x, ν⟩‖ ≤ s * (Multiscale.layerScale L K Ω x)⁻¹ ^ 2) :
    ‖ScaledSup.ofFun (layerCurlScaling A L K N Ω) Z‖ ≤ 2 * s := by
  rw [CurlNorm.norm_le_iff (by positivity)]
  refine ⟨fun l ↦ ?_, fun p ↦ ?_⟩
  · dsimp only [ScaledSup.toFun_ofFun]
    have hl : 0 < Multiscale.layerScale L K Ω l.site :=
      Multiscale.layerScale_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _
    have h0 : 0 ≤ s * (Multiscale.layerScale L K Ω l.site)⁻¹ := by positivity
    have h1 := hZ l
    nlinarith
  · dsimp only [ScaledSup.toFun_ofFun]
    rw [curlC, curl_apply]
    have e : Z ⟨p.site, p.dir1⟩ + Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ -
        Z ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - Z ⟨p.site, p.dir2⟩ =
        (Z ⟨p.site + Pi.single p.dir1 1, p.dir2⟩ - Z ⟨p.site, p.dir2⟩) -
          (Z ⟨p.site + Pi.single p.dir2 1, p.dir1⟩ - Z ⟨p.site, p.dir1⟩) := by abel
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 := hdZ p.site p.dir1 p.dir2
    have h2 := hdZ p.site p.dir2 p.dir1
    linarith

/-- **The layered curl-aware norm bounds the field and its curl** (the converse of
`norm_ofFun_layerCurlScaling_le_two_mul` for the first entry of CMP 102b (152) and the curl). At
the flat background (U₀ = 1), the §F use of CMP 102b; the regular-background form is owed. WEAKER
THAN THE PRINT, said first: the curl only, not the first differences of (152). -/
theorem norm_le_and_norm_curlC_le_of_norm_ofFun_layerCurlScaling_le {N K : ℕ} [NeZero N]
    {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (Z : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) {r : ℝ} (hr : 0 ≤ r)
    (hZ : ‖ScaledSup.ofFun (layerCurlScaling A L K N Ω) Z‖ ≤ r) :
    (∀ l, ‖Z l‖ ≤ r * (Multiscale.layerScale L K Ω l.site)⁻¹) ∧
      ∀ p, ‖curlC (Pi.single · 1) Z p‖ ≤ r * (Multiscale.layerScale L K Ω p.site)⁻¹ ^ 2 := by
  have h := (CurlNorm.norm_le_iff hr).1 hZ
  simpa only [ScaledSup.toFun_ofFun] using h

variable (A L) in
/-- **The range of the change of variables of the (0.4) chart on fields with the first two entries
of (152)** (CMP 102b (152), F.md:59–65, PDF p. 301; (157), F.md:85–89, PDF p. 302: "`A′` satisfies
(152) with 36 instead of 9"). At the flat background (U₀ = 1), the §F use of CMP 102b; the
regular-background form is owed. WEAKER THAN THE PRINT, said first: only the first two entries of
(152) enter (the field and its first differences), through the layered curl-aware ball of radius
`2 s`; the conclusion is in that ball (`‖A′‖ < 36 c`), not the four entries of (152); the chart is
the (0.4) chart with `Ω₀` the domain of a domain sequence; `c₀` and `ϱ₀` depend on `d`, `L` and
`A` only and are bound before the volume, the depth, the domains, the order, `c` and the field.
It does NOT produce the critical configuration (CMP 99a Theorem 2 at the cube, owed) and does not
show that `A′` is a minimum. There are `c₀ > 0` and `ϱ₀` such that for every tower with
`2 (R + 1) ≤ L N`, domain sequence separated by `ϱ ≥ ϱ₀`, complete order `o`, `0 ≤ c ≤ c₀`, and
every field `A₀` with `‖A₀(l)‖ ≤ s ℓ(l₋)⁻¹`, first differences `≤ s ℓ(x)⁻²`, `2 s < 9 c`:
`A₀ = A′ − H D(A′)` (`H = towerFlatVariationalH`, `D = towerFlatLinearizingMap`) for exactly one
`A′` with `‖A′‖ ≤ 36 c`, and that `A′` has `‖A′‖ < 36 c`. -/
theorem exists_unique_sub_linearizingMap_eq_of_norm_sub_le_structureNewCoordC [Nonempty ι]
    [FiniteDimensional ℂ A] (hL : 2 ≤ L) :
    ∃ c₀ > 0, ∃ ϱ₀ : ℝ, ∀ ϱ : ℝ, ϱ₀ ≤ ϱ →
    ∀ (N K Mc : ℕ) [NeZero N] (Ω : ℕ → Finset (ι → ZMod (towerSize L N K))),
      IsDomainSequence L N K Mc ϱ Ω → 2 * (coarsePlaquetteRadius ι L + 1) ≤ L * N →
      ∀ o : List ι, o.Nodup → (∀ μ, μ ∈ o) → ∀ c : ℝ, 0 ≤ c → c ≤ c₀ →
      ∀ (A₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → A) (s : ℝ), 0 ≤ s → 2 * s < 9 * c →
      (∀ l, ‖A₀ l‖ ≤ s * (Multiscale.layerScale L K Ω l.site)⁻¹) →
      (∀ (x : ι → ZMod (towerSize L N K)) (μ ν : ι),
        ‖A₀ ⟨x + Pi.single μ 1, ν⟩ - A₀ ⟨x, ν⟩‖ ≤ s * (Multiscale.layerScale L K Ω x)⁻¹ ^ 2) →
      ∃ A' : ScaledSup (layerCurlScaling A L K N Ω), ‖A'‖ < 36 * c ∧
        A' - towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o A') =
          ScaledSup.ofFun (layerCurlScaling A L K N Ω) A₀ ∧
        ∀ A'' : ScaledSup (layerCurlScaling A L K N Ω), ‖A''‖ ≤ 36 * c →
          A'' - towerFlatVariationalH A L K N Ω o (towerFlatLinearizingMap A L K N Ω o A'') =
            ScaledSup.ofFun (layerCurlScaling A L K N Ω) A₀ → A'' = A' := by
  obtain ⟨ρ, hρ, M, hM, η, hη, ϱ₀, H⟩ := isLayeredChart_structureNewCoordC (ι := ι) A L hL
  have hβ : 0 < min (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))
      (1 / (4 * η * (2 * (24 * M / ρ ^ 2)) + 1)) := by positivity
  refine ⟨min (min (ρ / 8) (1 / (4 * (24 * M / ρ ^ 2) * η + 1)))
      (1 / (4 * η * (2 * (24 * M / ρ ^ 2)) + 1)) / 72, by positivity, ϱ₀,
    fun ϱ hϱ N K Mc _ Ω hΩ hN o ho ho' c hc hcc A₀ s hs hsc hA₀ hdA₀ ↦ ?_⟩
  obtain ⟨hΦ, -⟩ := H ϱ hϱ N K Mc Ω hΩ hN o ho ho'
  have hnorm := norm_ofFun_layerCurlScaling_le_two_mul (A := A) A₀ hs hA₀ hdA₀
  exact hΦ.exists_unique_sub_linearizingMap_eq (by linarith) (lt_of_le_of_lt hnorm hsc)

end LatticeGauge
