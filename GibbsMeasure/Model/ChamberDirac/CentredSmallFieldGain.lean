/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.ChamberDirac.CentredDepth
public import GibbsMeasure.Model.ChamberDirac.CharacterSmallFieldGain

/-!
# FBM1 Proposition 6.2 at a boundary character on FBM1's centred objects

FBM1 and QED3 centre their blocks and `M`-cubes (QED3.tex 31a47c5 l.6884–6887, l.7210–7211); the
carrier's are cornered. `ChamberDirac/CentredCharacter` and `ChamberDirac/CentredDepth` transport
the objects of FBM1 Proposition 6.1 along `g = blockSymm 1 1 ⌊sc/2⌋` (`x ↦ x + ⌊sc/2⌋`). This
file transports the domains of Proposition 6.2 (`R̃_k` on the centred enlargements
`□† = □^{∼L}`, and `𝔛_k`) and restates the small-field gain
(`exists_chargeCeiling_norm_symmetrizedTerm_add_seam_sub_le_forall_level`) on the centred objects
at every boundary character.

## Main results

* `LatticeGauge.Abelian.IsLocallyRegular.translate`,
  `LatticeGauge.Abelian.IsDifferenceBounded.translate`,
  `LatticeGauge.Abelian.mem_differenceDomain_translate`: the local norms and `𝔛_k` are
  translation covariant.
* `AffineSignedPerm.mem_differenceDomain_pullbackEquiv_symm_blockSymm`: `𝔛_k` is stable under
  `(g*)⁻¹` for every translation `g`.
* `AffineSignedPerm.mem_gaugeDomain_pullbackEquiv_symm_translate_half_pow`: FBM1's `R̃_k` on the
  centred cubes is carried by `(g*)⁻¹` into the carrier's `gaugeDomain` on the cornered cubes;
  witness `AffineSignedPerm.zero_mem_centred_gaugeDomain`.
* `AffineSignedPerm.exists_chargeCeiling_centred_norm_symmetrizedTerm_add_sub_le_forall_level`:
  FBM1 Proposition 6.2 at level zero and every depth `k₀ ≥ 1`, every boundary character, one tuple
  of constants, on FBM1's centred objects.

Home (later): the three translation lemmas next to `IsLocallyRegular` (`LatticeGauge/Abelian/
LineDomain`) and `IsDifferenceBounded` (`AbelianGauge/Renormalization/Activity`);
`mem_differenceDomain_pullbackEquiv_symm_blockSymm` and
`mem_gaugeDomain_pullbackEquiv_symm_translate_half_pow` next to
`isLocallyGaugeBounded_pullbackEquiv_symm_translate_half_pow` (`ChamberDirac/CentredCharacter`).

## References

* FBM1: *Chamber fermion locality and local integration* (QED3/OLD/Submanuscripts), §6.
-/

@[expose] public section

noncomputable section

open Finset Function Matrix CubicalCell CubicalCochain EuclideanSpace LatticeGauge Parametrix
open LatticeGauge.Abelian ZMod Complex SimpleGraph AbelianGauge.Extraction
open scoped Kronecker

namespace LatticeGauge.Abelian

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

/-- **The local norms are translation covariant**: if `B` is locally regular on `S`, the
translated field `B(· - a)` is locally regular on `S + a` with the same bounds. -/
theorem IsLocallyRegular.translate {n : ℕ} {S : Set (ι → ZMod m)} {θ t₁ t₂ t₃ : ℝ}
    {B : LatticeLink (ι → ZMod m) ι → ℂ} (h : IsLocallyRegular n S θ t₁ t₂ t₃ B)
    (a : ι → ZMod m) :
    IsLocallyRegular n {y | y - a ∈ S} θ t₁ t₂ t₃ fun l ↦ B ⟨l.site - a, l.dir⟩ := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y hy μ hyμ ↦ ?_, fun y hy α hyα μ hyμ hyαμ ↦ ?_,
    fun y r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, add_sub_right_comm] at hy hyμ
    exact h1 (y - a) hy μ hyμ
  · simp only [Set.mem_ofPred_eq, add_sub_right_comm] at hy hyα hyμ hyαμ ⊢
    exact h2 (y - a) hy α hyα μ hyμ hyαμ
  · simp only [Set.mem_ofPred_eq, add_sub_right_comm] at hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ ⊢
    exact h3 (y - a) r α μ hr hy hyα hyr hyrα hyμ hyαμ hyrμ hyrαμ

omit [Fintype ι] in
/-- **`𝔛_k` is translation invariant** (the bounds of `IsDifferenceBounded`). -/
theorem IsDifferenceBounded.translate {n : ℕ} {t₁ t₂ : ℝ} {C : LatticeLink (ι → ZMod m) ι → ℂ}
    (h : IsDifferenceBounded n t₁ t₂ C) (a : ι → ZMod m) :
    IsDifferenceBounded n t₁ t₂ fun l ↦ C ⟨l.site - a, l.dir⟩ :=
  ⟨fun y μ ↦ h.1 (y - a) μ, fun y α μ ↦ by
    simpa only [add_sub_right_comm] using h.2 (y - a) α μ⟩

omit [Fintype ι] in
/-- **`𝔛_k` is translation invariant** (QED3.tex 31a47c5 l.8420–8424). -/
theorem mem_differenceDomain_translate {n : ℕ} {t₁ t₂ : ℝ} {C : LatticeLink (ι → ZMod m) ι → ℂ}
    (h : C ∈ differenceDomain n t₁ t₂) (a : ι → ZMod m) :
    (fun l ↦ C ⟨l.site - a, l.dir⟩) ∈ differenceDomain n t₁ t₂ := by
  obtain ⟨t₁', h₁, t₂', h₂, hC⟩ := h
  exact ⟨t₁', h₁, t₂', h₂, IsDifferenceBounded.translate hC a⟩

end LatticeGauge.Abelian

namespace AffineSignedPerm

variable {n : ℕ}

/-- **`𝔛_k` is stable under translations of the connection**: for `g = blockSymm 1 1 a`,
`(g*)⁻¹ 𝒞 ∈ 𝔛_k` when `𝒞 ∈ 𝔛_k` (`pullbackEquiv_symm_blockSymm_one_one_linkEquiv`,
`mem_differenceDomain_translate`). -/
theorem mem_differenceDomain_pullbackEquiv_symm_blockSymm {N : ℕ} (a : Fin (n + 1) → ℤ)
    {p : ℕ} {t₁ t₂ : ℝ} {𝒞 : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ}
    (h : (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain p t₁ t₂) :
    (fun l ↦ (((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).pullbackEquiv ℂ 1).symm
      𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain p t₁ t₂ := by
  have e : (fun l ↦ (((blockSymm 1 1 a).toLatticeIsometry (torusCast_single N)).pullbackEquiv
      ℂ 1).symm 𝒞 (LatticeLink.equivCubicalCell l)) = fun l ↦
        (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l))
          ⟨l.site - fun i ↦ (a i : ZMod N), l.dir⟩ := funext fun l ↦ by
    simp only [LatticeLink.equivCubicalCell_apply]
    exact pullbackEquiv_symm_blockSymm_one_one_linkEquiv a 𝒞 l.site l.dir
  rw [e]
  exact mem_differenceDomain_translate h _

/-- **FBM1's gauge domain `R̃_k` on the centred cubes is the carrier's, translated**
(QED3.tex 31a47c5 l.6211–6218 and l.8412–8419 at level `k`, the local version on
`□† = □^{∼L}`, the enlargement by `L M` of side `(2L + 1) M`, l.5861–5862, in the unit-lattice
variables with the mesh-normalized norms of `IsLocallyRegular`): on the fine torus
`(ℤ/L^k L N')^(n+1)` with `sc = L^k M` fine sites per `M`-cube (`sc` odd; centre `sc c`,
enlargement `|y - sc c|_∞ < (2L + 1) sc / 2`), if `𝒜 = A₀ + A₁` with `A₁` regular below some
bounds `tᵢ < θᵢ` on the whole torus and `A₀` real with, on the centred enlargement of every
`M`-cube, a real-gauge representative regular below some bounds `uᵢ < θᵢ`, then `(g*)⁻¹ 𝒜`
(`g = blockSymm 1 1 ⌊sc/2⌋`) lies in the carrier's `gaugeDomain` on the cornered `M`-cubes
enlarged by `L M` (`norm_valMinAbs_sub_half_sub_lt_of_mem_enlargedCube` at `r = L`,
`IsLocallyRegular.translate`). -/
theorem mem_gaugeDomain_pullbackEquiv_symm_translate_half_pow {L N' k sc M K : ℕ}
    [NeZero L] [NeZero N'] [NeZero K] (hNK : sc * K = L ^ k * (L * N'))
    (hscM : sc = L ^ k * M) (hsc : Odd sc) {θ θ₁ θ₂ θ₃ : ℝ}
    {𝒜 : CubicalCell (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) 1 → ℂ}
    (h𝒜 : ∃ t₁ < θ₁, ∃ t₂ < θ₂, ∃ t₃ < θ₃, ∃ u₁ < θ₁, ∃ u₂ < θ₂, ∃ u₃ < θ₃,
      ∃ A₀ A₁ : LatticeLink (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) → ℂ,
      (fun l ↦ 𝒜 (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
      IsLocallyRegular (L ^ k) Set.univ θ t₁ t₂ t₃ A₁ ∧ ∀ c : Fin (n + 1) → ZMod K,
        ∃ lam : (Fin (n + 1) → ZMod (L ^ k * (L * N'))) → ℝ,
        IsLocallyRegular (L ^ k) {y | ‖fun σ ↦ (y σ - ((sc * (c σ).val : ℕ) :
            ZMod (L ^ k * (L * N')))).valMinAbs‖ < (2 * (L : ℝ) + 1) * (sc : ℝ) / 2} θ u₁ u₂ u₃
          fun l ↦ A₀ l - (gradient (Pi.single · 1) lam l : ℂ)) :
    (fun l ↦ (((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ k * (L * N')))).pullbackEquiv ℂ 1).symm 𝒜
        (LatticeLink.equivCubicalCell l)) ∈
      gaugeDomain (L ^ k) (L * N') M ((L * M : ℕ) : ℝ) θ θ₁ θ₂ θ₃ := by
  obtain ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, u₁, hu₁, u₂, hu₂, u₃, hu₃, A₀, A₁, hA, hre, hA₁, hloc⟩ :=
    h𝒜
  set a : Fin (n + 1) → ZMod (L ^ k * (L * N')) :=
    fun _ ↦ (((sc / 2 : ℕ) : ℤ) : ZMod (L ^ k * (L * N'))) with ha
  have hAB : ∀ l : LatticeLink (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)),
      (((blockSymm 1 1 fun _ : Fin (n + 1) ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
        (torusCast_single (L ^ k * (L * N')))).pullbackEquiv ℂ 1).symm 𝒜
        (LatticeLink.equivCubicalCell l) = (A₀ + A₁) ⟨l.site - a, l.dir⟩ := fun l ↦ by
    rw [← hA]
    simp only [LatticeLink.equivCubicalCell_apply]
    exact pullbackEquiv_symm_blockSymm_one_one_linkEquiv _ 𝒜 l.site l.dir
  refine ⟨t₁, ht₁, t₂, ht₂, t₃, ht₃, u₁, hu₁, u₂, hu₂, u₃, hu₃,
    fun l ↦ A₀ ⟨l.site - a, l.dir⟩, fun l ↦ A₁ ⟨l.site - a, l.dir⟩, funext fun l ↦ hAB l,
    fun l ↦ hre _, (hA₁.translate a).mono (fun y _ ↦ Set.mem_univ (y - a)) le_rfl le_rfl le_rfl,
    fun z₀ ↦ ?_⟩
  obtain ⟨lam, hlam⟩ := hloc fun σ ↦ (((z₀ σ).val / M : ℕ) : ZMod K)
  refine ⟨fun y ↦ lam (y - a), ?_⟩
  have hgrad : (fun l : LatticeLink (Fin (n + 1) → ZMod (L ^ k * (L * N'))) (Fin (n + 1)) ↦
      A₀ ⟨l.site - a, l.dir⟩ - ((gradient (Pi.single · 1) (fun y ↦ lam (y - a)) l : ℝ) : ℂ)) =
      fun l ↦ (fun l ↦ A₀ l - (gradient (Pi.single · 1) lam l : ℂ)) ⟨l.site - a, l.dir⟩ :=
    funext fun l ↦ by
      simp only [gradient_apply, LatticeLink.target, add_sub_right_comm]
  rw [hgrad]
  exact (hlam.translate a).mono (fun y hy ↦
    norm_valMinAbs_sub_half_sub_lt_of_mem_enlargedCube hNK hscM hsc L z₀ hy) le_rfl le_rfl le_rfl

/-- **Witness for the centred gauge domain**: the zero connection satisfies the source's `R̃_k` on
the centred enlargements at scale `p` (the hypothesis of
`mem_gaugeDomain_pullbackEquiv_symm_translate_half_pow` and
`exists_chargeCeiling_centred_norm_symmetrizedTerm_add_sub_le_forall_level`, there at
`p = L^k` and radius `(2L + 1) sc / 2`) for all positive bounds, every Hölder exponent `θ` and
every radius `R`. -/
theorem zero_mem_centred_gaugeDomain {N K sc : ℕ} (p : ℕ) (θ R : ℝ) {θ₁ θ₂ θ₃ : ℝ}
    (h₁ : 0 < θ₁) (h₂ : 0 < θ₂) (h₃ : 0 < θ₃) :
    ∃ t₁ < θ₁, ∃ t₂ < θ₂, ∃ t₃ < θ₃, ∃ u₁ < θ₁, ∃ u₂ < θ₂, ∃ u₃ < θ₃,
      ∃ A₀ A₁ : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℂ,
      (fun l ↦ (0 : CubicalCell (Fin (n + 1) → ZMod N) (Fin (n + 1)) 1 → ℂ)
        (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
      IsLocallyRegular p Set.univ θ t₁ t₂ t₃ A₁ ∧ ∀ c : Fin (n + 1) → ZMod K,
        ∃ lam : (Fin (n + 1) → ZMod N) → ℝ,
        IsLocallyRegular p {y | ‖fun σ ↦ (y σ - ((sc * (c σ).val : ℕ) : ZMod N)).valMinAbs‖ < R}
          θ u₁ u₂ u₃ fun l ↦ A₀ l - (gradient (Pi.single · 1) lam l : ℂ) := by
  refine ⟨0, h₁, 0, h₂, 0, h₃, 0, h₁, 0, h₂, 0, h₃, 0, 0, funext fun _ ↦ by simp,
    fun _ ↦ by simp, isLocallyRegular_zero le_rfl le_rfl le_rfl, fun _ ↦ ⟨0, ?_⟩⟩
  have e : (fun l : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) ↦
      (0 : LatticeLink (Fin (n + 1) → ZMod N) (Fin (n + 1)) → ℂ) l -
        (gradient (Pi.single · 1) (0 : (Fin (n + 1) → ZMod N) → ℝ) l : ℂ)) = 0 :=
    funext fun l ↦ by simp
  rw [e]
  exact isLocallyRegular_zero le_rfl le_rfl le_rfl

/-- **Reduction of FBM1 Proposition 6.2 at every level and every boundary character on FBM1's
centred objects** (QED3.tex 31a47c5 `prop:determinant-small-field-gain`,
eq:determinant-small-field-gain l.8444–8450, at the characters of l.6428–6431; NOT the source
statement: a CORRECTED theorem after a counterexample, Divergences QED3-CHAR-EVENNESS — at a
non-real character the left side is the difference of the corrected total-connection term
`E^{d,c}` (parity in the total connection), not of the source's fixed-character `E^d`, see below;
FBM1's data at level zero and at every depth `k₀ ≥ 1`, one tuple of constants for all levels and
characters; the constant `a'` satisfies FBM1's eq:zero-row-bounds (l.7146–7161, both bounds, at
the rate `γd`, `N_γ` in the Euclidean spinor norm of l.7783, and at `k = 0` also in `N_γ^ker` of
the kernel `48 F⁻¹` of the chamber measure, l.7158–7161, l.6450–6452) at
the zero-field operators over the blocks translated by every `t` (the carrier's cornered blocks
`t = 0`, FBM1's centred unit and `L`-blocks `t j = ⌊L^j/2⌋`), at every unitary character
(`IsZeroRowConstant`, `exists_isZeroRowConstant`), which at every character are this statement's
operators at `C = B_χ` relabelled by `Φ` (`F₀c(B_χ) + i y γ₅`, `Fc(B_χ)` and the propagators'
operators, which read `(g*)⁻¹ B_χ = seam α`: the conjunct's operators at `t = 0` and the
character `e • α`); the bounds there: `IsZeroRowConstant.centred_levelZero_seam_connection`,
`IsZeroRowConstant.centred_pos_level_seam_connection` (at `C = 0`, `B_χ` at `α = 0`, also
`IsZeroRowConstant.centred_levelZero_zero_connection`,
`IsZeroRowConstant.centred_pos_level_zero_connection`);
and `E^{d,c}` at a general unitary character is the CORRECTED total-connection term of
`exists_chargeCeiling_centred_expansion_add_seam_forall_level` (Divergences QED3-CHAR-EVENNESS:
the symmetrization acts on the total connection `T = 𝒞 + B_χ` or `𝒜 + 𝒞 + B_χ`, not on the
background at the fixed character, so the two differ at non-real characters); at the real
characters it is the printed fixed-character term). On FBM1's
centred objects of `exists_chargeCeiling_centred_expansion_add_seam_forall_level` (the seam
`B_χ = g* (seam α)` of the character `χ_ν = e^{i e α {ν}}`, `g = blockSymm 1 1 ⌊sc/2⌋`, and
`E^{d,c}(X, ·) = symmetrizedTerm Ẽ^c(X, ·)` at level zero and at depth `k₀`), at QED3's torus size
(l.7208–7209) and under eq:determinant-gain-conditions (l.8436–8441) at `M = sc` (level zero) and
`M = sc / L^{k₀}` (depth `k₀`), for `𝒜` in the source's `R̃_k` on the centred enlargements
`□† = □^{∼L}` (l.5861–5862, l.6211–6218, l.8412–8419: `𝒜 = A₀ + A₁` with `A₁` below `e^{-3/4+iε}` in
the three mesh-normalized norms on the whole torus and `A₀` real with, on the enlargement
`|y - sc c|_∞ < (2L + 1) sc / 2` of every centred `M`-cube, a real-gauge representative below the
same bounds; any Hölder exponent `θ`), `𝒞 ∈ 𝔛_k` (l.8420–8424) and `X ∈ 𝒫_k` (face-connected),
`|E^{d,c}(X, 𝒜 + 𝒞 + B_χ) - E^{d,c}(X, 𝒞 + B_χ)| ≤ 8 C_d M³ e^{1/4} e^{-κ d_M(X)}` with FBM1's `C_d`
at `b = 1`, `c_X = 54` and the calibrated `C_w`, for every `C^F ≥ 32 a' e^{27 (κ + 2)}`, `C_P^ph`
and `γ_w ≥ 0`, for every Hölder exponent `0 < α_h < 1` (l.6944) and every `M` with FBM1's
`M ≥ M_F(a', C_V, κ + 2)` (`fermionThreshold`, eq:constants-M l.20907–20918, printed
`C_V = 2 e (42 + 6 b)` at `b = 1`, l.7167; FBM1's `κ' ≥ κ + 2`). Proof: `(g*)⁻¹ 𝒜` lies in the
carrier's `gaugeDomain` and `(g*)⁻¹ 𝒞 ∈ 𝔛_k`
(`mem_gaugeDomain_pullbackEquiv_symm_translate_half_pow`,
`mem_differenceDomain_pullbackEquiv_symm_blockSymm`); `E^{d,c}(X, D) = E^d(X, (g*)⁻¹ D)`
(`localDeterminantZero_levelZeroOperator_pullback_translate_half`,
`localDeterminantC_translate_half`, `symmetrizedTerm_comp_eq`) and `(g*)⁻¹ B_χ = seam α`; then the
cornered statement `exists_chargeCeiling_norm_symmetrizedTerm_add_seam_sub_le_forall_level`. -/
theorem exists_chargeCeiling_centred_norm_symmetrizedTerm_add_sub_le_forall_level (ρ : ℝ)
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (L : ℕ) [NeZero L] (hL : Odd L) (hL5 : 5 ≤ L) {ε : ℝ}
    (hε : 0 < ε) {αh : ℝ} (hαh0 : 0 < αh) (hαh1 : αh < 1) :
    ∃ γd : ℝ, 0 < γd ∧ ∃ a' : ℝ, 0 ≤ a' ∧
      (∀ t : ℕ → ℕ, IsZeroRowConstant ρ L αh γd a' t) ∧
      ∀ κ : ℝ, 0 ≤ κ → ∃ ē₀ : ℝ, 0 < ē₀ ∧ ∀ CF CPph γw : ℝ,
      0 ≤ γw → 32 * a' * Real.exp (27 * (κ + 2)) ≤ CF →
      (∀ (N' : ℕ) [NeZero N'], ∀ m : ℝ, 0 ≤ m → m ≤ 1 →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ 0 * (L * N') → L ∣ sc → Odd (sc / L) →
        3 * sc + L ≤ L ^ 0 * (L * N') → 4 * L < sc →
        fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤ (sc : ℝ) →
        L * sc ∣ L * N' → Odd ((L * N') / (L * sc)) → 13 ≤ (L * N') / (L * sc) →
        ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
        8 * (sc : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
        (sc : ℝ) * (-Real.log e) ^ 2 ≤ ((L * N' : ℕ) : ℝ) →
        ∀ (θ : ℝ) (𝒜 𝒞 : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ),
        (∃ t₁ < e ^ (-3 / 4 + ε), ∃ t₂ < e ^ (-3 / 4 + 2 * ε), ∃ t₃ < e ^ (-3 / 4 + 3 * ε),
          ∃ u₁ < e ^ (-3 / 4 + ε), ∃ u₂ < e ^ (-3 / 4 + 2 * ε), ∃ u₃ < e ^ (-3 / 4 + 3 * ε),
          ∃ A₀ A₁ : LatticeLink (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) → ℂ,
          (fun l ↦ 𝒜 (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
          IsLocallyRegular (L ^ 0) Set.univ θ t₁ t₂ t₃ A₁ ∧ ∀ c : Fin 3 → ZMod K,
            ∃ lam : (Fin 3 → ZMod (L ^ 0 * (L * N'))) → ℝ,
            IsLocallyRegular (L ^ 0) {y | ‖fun σ ↦ (y σ - ((sc * (c σ).val : ℕ) :
                ZMod (L ^ 0 * (L * N')))).valMinAbs‖ < (2 * (L : ℝ) + 1) * (sc : ℝ) / 2}
              θ u₁ u₂ u₃ fun l ↦ A₀ l - (gradient (Pi.single · 1) lam l : ℂ)) →
        (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain (L ^ 0)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
        let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
          (torusCast_single (L ^ 0 * (L * N')))
        let Φ : ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ≃
            ((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) :=
          (chamberEquiv (MulAction.toPerm (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)))
            1).prodCongr (Equiv.refl (Fin 2 ⊕ Fin 2))
        let Bχ : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ :=
          pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1
            fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ)
        let F₀c : (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
            Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
              (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
          fun C ↦ chamberDiracC (torusCast (L ^ 0 * (L * N')))
              (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
            ![6, 6 * √2, 6 * √2, 6] ρ (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i)
            (expLinkC e C) + (((L : ℝ)⁻¹ : ℝ) : ℂ) • blockMeanUnits (s := Fin 2 ⊕ Fin 2)
            (fun v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3) ↦
              torusCoarse L N' (torusCoarse (L ^ 0) (L * N') v.1 +
                fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
            (expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ)
                (v : (Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) ↦ (contourSumₗ
                (fun ν : Fin 3 ↦ torusCast (L ^ 0 * (L * N')) (Pi.single ν 1))
                (torusCast (L ^ 0 * (L * N'))
                  ((L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
                (torusLift v.1 -
                  (L : ℤ) • blockIndex L (torusLift v.1 + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
                (latticeLinkField D)) C)
        let Kc : Finset (Fin 3 → ZMod K) → ℝ →
            (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) →
            Matrix (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
              (((Fin 3 → ZMod (L ^ 0 * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
          fun Z y C ↦ (levelZeroPolymerKernel (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
              ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ 0 * (L * N')))
              (fun x ↦ torusCoarse L N' (torusCoarse (L ^ 0) (L * N') x)) L
              (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) (fromBlocks 0 1 1 0)
              (L : ℝ)⁻¹ sc (expLinkC e ((ψ.pullbackEquiv ℂ 1).symm C))
              (expPhaseC e (nestedPhaseMap (torusCast (L ^ 0 * (L * N'))) L 1 torusLift)
                ((ψ.pullbackEquiv ℂ 1).symm C))
              (fun k ↦ cubeNeighbours k) Z y).submatrix Φ Φ
        let Et : Finset (Fin 3 → ZMod K) →
            (CubicalCell (Fin 3 → ZMod (L ^ 0 * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z C ↦
          localDeterminantZero (F₀c C) (1 ⊗ₖ fromBlocks 0 1 1 0) (fun y ↦ Kc Z y C)
        ∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        ‖symmetrizedTerm (Et X) (𝒜 + 𝒞 + Bχ) - symmetrizedTerm (Et X) (𝒞 + Bχ)‖ ≤
          8 * (16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * (sc : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * (sc : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1)) * (sc : ℝ) ^ 3 *
            e ^ (1 / 4 : ℝ) * Real.exp (-(κ * AbelianGauge.Polymer.size K X))) ∧
      (∀ (N' k₀ : ℕ) [NeZero N'], 1 ≤ k₀ → ∀ m : ℝ, 0 ≤ m → m ≤ 1 / (L ^ k₀ : ℕ) →
        ∀ (sc K : ℕ) [NeZero K], sc * K = L ^ k₀ * (L * N') → L * L ^ k₀ ∣ sc →
        Odd (sc / (L * L ^ k₀)) → 3 * sc + L * L ^ k₀ ≤ L ^ k₀ * (L * N') →
        4 * (L * L ^ k₀) < sc →
        fermionThreshold L (2 * Real.exp 1 * (42 + 6 * 1)) a' (κ + 2) ≤ ((sc / L ^ k₀ : ℕ) : ℝ) →
        L * (sc / L ^ k₀) ∣ L * N' → Odd ((L * N') / (L * (sc / L ^ k₀))) →
        13 ≤ (L * N') / (L * (sc / L ^ k₀)) →
        ∀ e : ℝ, 0 < e → e ≤ ē₀ → 9 ≤ -Real.log e → e ^ ε ≤ 1 / 4 →
        8 * ((sc / L ^ k₀ : ℕ) : ℝ) * (-Real.log e / 4 + 4) * e ^ ε ≤ 1 →
        ((sc / L ^ k₀ : ℕ) : ℝ) * (-Real.log e) ^ 2 ≤ ((L * N' : ℕ) : ℝ) →
        ∀ (θ : ℝ) (𝒜 𝒞 : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ),
        (∃ t₁ < e ^ (-3 / 4 + ε), ∃ t₂ < e ^ (-3 / 4 + 2 * ε), ∃ t₃ < e ^ (-3 / 4 + 3 * ε),
          ∃ u₁ < e ^ (-3 / 4 + ε), ∃ u₂ < e ^ (-3 / 4 + 2 * ε), ∃ u₃ < e ^ (-3 / 4 + 3 * ε),
          ∃ A₀ A₁ : LatticeLink (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) → ℂ,
          (fun l ↦ 𝒜 (LatticeLink.equivCubicalCell l)) = A₀ + A₁ ∧ (∀ l, (A₀ l).im = 0) ∧
          IsLocallyRegular (L ^ k₀) Set.univ θ t₁ t₂ t₃ A₁ ∧ ∀ c : Fin 3 → ZMod K,
            ∃ lam : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) → ℝ,
            IsLocallyRegular (L ^ k₀) {y | ‖fun σ ↦ (y σ - ((sc * (c σ).val : ℕ) :
                ZMod (L ^ k₀ * (L * N')))).valMinAbs‖ < (2 * (L : ℝ) + 1) * (sc : ℝ) / 2}
              θ u₁ u₂ u₃ fun l ↦ A₀ l - (gradient (Pi.single · 1) lam l : ℂ)) →
        (fun l ↦ 𝒞 (LatticeLink.equivCubicalCell l)) ∈ differenceDomain (L ^ k₀)
          (e ^ (-1 + 2 * ε)) (e ^ (-1 + 3 * ε)) →
        ∀ α : Set.powersetCard (Fin 3) 1 → ℝ,
        let ψ := (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)).toLatticeIsometry
          (torusCast_single (L ^ k₀ * (L * N')))
        let Φ : ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) ≃
            ((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2) :=
          (chamberEquiv (MulAction.toPerm (blockSymm 1 1 fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)))
            1).prodCongr (Equiv.refl (Fin 2 ⊕ Fin 2))
        let Bχ : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ :=
          pullback ψ.toFun ψ.dirs ψ.sign (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1
            fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ)
        let βc : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) → Fin 3 → ZMod (L * N') :=
          fun v ↦ torusCoarse (L ^ k₀) (L * N')
            (v.1 + fun _ ↦ (((L ^ k₀ / 2 : ℕ) : ℤ) : ZMod (L ^ k₀ * (L * N'))))
        let ψc : (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) →
            (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) → ℂˣ := fun C ↦
          expPhaseC e (fun (D : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ)
              (v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) ↦
              (∑ j ∈ range k₀, contourSumₗ
                (fun ν : Fin 3 ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single ν 1))
                (torusCast (L ^ k₀ * (L * N')) (((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                  (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ))))
                (((L ^ j : ℕ) : ℤ) • blockIndex (L ^ j)
                    (torusLift v.1 + fun _ ↦ ((L ^ j / 2 : ℕ) : ℤ)) -
                  ((L ^ (j + 1) : ℕ) : ℤ) • blockIndex (L ^ (j + 1))
                    (torusLift v.1 + fun _ ↦ ((L ^ (j + 1) / 2 : ℕ) : ℤ)))).complexExtend
                (latticeLinkField D)) C
        let Pc : (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) →
            Matrix ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2))
              ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2)) ℂ := fun C ↦
          blockMeanUnits (fun z : Fin 3 → ZMod (L * N') ↦
              torusCoarse L N' (z + fun _ ↦ (((L / 2 : ℕ) : ℤ) : ZMod (L * N'))))
            (expPhaseC e (fun
                (D : CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ)
                (z : Fin 3 → ZMod (L * N')) ↦
                (contourSumₗ (fun ν : Fin 3 ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single ν 1))
                  (torusCast (L ^ k₀ * (L * N')) (((L ^ (k₀ + 1) : ℕ) : ℤ) •
                    blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ))))
                  (((L ^ k₀ : ℕ) : ℤ) • torusLift z - ((L ^ (k₀ + 1) : ℕ) : ℤ) •
                    blockIndex L (torusLift z + fun _ ↦ ((L / 2 : ℕ) : ℤ)))).complexExtend
                  (latticeLinkField D)) C)
        let Gc : Finset (Fin 3 → ZMod K) →
            (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℝ →
            Matrix (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2))
              (((Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) ℂ :=
          fun Z C y ↦
          (blockedPropagatorC (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ))
                ![6, 6 * √2, 6 * √2, 6] ρ (torusCast (L ^ k₀ * (L * N'))) L (L ^ k₀)
                (m + ρ / 2 * ∑ i, (![6, 6 * √2, 6 * √2, 6] : Fin 4 → ℝ) i) sc
                (fromBlocks 0 1 1 0) ((L ^ k₀ : ℕ) : ℝ)⁻¹ (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹
                (expLinkC e ((ψ.pullbackEquiv ℂ 1).symm C))
                (blockAverageUnits
                  (fun v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) ↦
                    torusCoarse (L ^ k₀) (L * N') v.1)
                  (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift)
                    ((ψ.pullbackEquiv ℂ 1).symm C)))
                (blockLiftUnits
                  (fun v : (Fin 3 → ZMod (L ^ k₀ * (L * N'))) × SignedPerm (Fin 3) ↦
                    torusCoarse (L ^ k₀) (L * N') v.1)
                  (expPhaseC e (nestedPhaseMap (torusCast (L ^ k₀ * (L * N'))) L k₀ torusLift)
                    ((ψ.pullbackEquiv ℂ 1).symm C)))
                (blockMeanUnits (torusCoarse L N') (expPhaseC e
                  (coarseTransportMap (torusCast (L ^ k₀ * (L * N'))) L k₀ (L * N'))
                    ((ψ.pullbackEquiv ℂ 1).symm C)))
            (fun k ↦ cubeNeighbours k) Z y).submatrix Φ Φ
        let Sc : Matrix ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2))
            ((Fin 3 → ZMod (L * N')) × (Fin 2 ⊕ Fin 2)) ℂ := 1 ⊗ₖ fromBlocks 0 1 1 0
        let Et : Finset (Fin 3 → ZMod K) →
            (CubicalCell (Fin 3 → ZMod (L ^ k₀ * (L * N'))) (Fin 3) 1 → ℂ) → ℂ := fun Z C ↦
          localDeterminant Sc (Pc C) (blockPenaltyCoeff L k₀) (L : ℝ)⁻¹
            (((L ^ k₀ : ℕ) : ℝ)⁻¹ * blockPenaltyCoeff L k₀ ^ 2)
            (blockAverageUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C))
            (blockLiftUnits (s := Fin 2 ⊕ Fin 2) βc (ψc C)) (Gc Z C)
        ∀ X : Finset (Fin 3 → ZMod K),
        ((cubeWallGraph (Fin 3) (ZMod K)).induce (X : Set (Fin 3 → ZMod K))).Connected →
        ‖symmetrizedTerm (Et X) (𝒜 + 𝒞 + Bχ) - symmetrizedTerm (Et X) (𝒞 + Bχ)‖ ≤
          8 * (16 * 54 * (64 * (72 ^ 54 / 36) * max CF
            (max (116 * CPph * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (402 * (1 / 54 : ℝ)))
              (4 * Real.exp (2 * γw) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ (27 * (1 / 54 : ℝ))))) *
            max (Real.pi / 2 * Real.exp 1 * (1 + 2 * Real.exp 1))
              (2 + 58 * Real.exp 1 + Real.exp 1)) * ((sc / L ^ k₀ : ℕ) : ℝ) ^ 3 *
            e ^ (1 / 4 : ℝ) * Real.exp (-(κ * AbelianGauge.Polymer.size K X))) := by
  obtain ⟨γd, hγd, a', ha', Z, H⟩ :=
    exists_chargeCeiling_norm_symmetrizedTerm_add_seam_sub_le_forall_level ρ hρ hρ1 L hL hL5 hε
      hαh0 hαh1
  refine ⟨γd, hγd, a', ha', Z, fun κ hκ ↦ ?_⟩
  obtain ⟨ē₀, hē₀, H⟩ := H κ hκ
  refine ⟨ē₀, hē₀, fun CF CPph γw hγw hCF ↦ ⟨fun N' _ m hm0 hm1 sc K _ hNK hdvd hodd hN3
    hsc hM hLM hoddM h13 e he he₀ hv heε hgain hℓ θ 𝒜 𝒞 h𝒜 h𝒞 α ↦ ?_, fun N' k₀ _ hk₀ m hm0
      hm1 sc K _ hNK hdvd hodd hN3 hsc hM hLM hoddM h13 e he he₀ hv heε hgain hℓ θ 𝒜 𝒞 h𝒜 h𝒞
      α ↦ ?_⟩⟩
  · intro ψ Φ Bχ F₀c Kc Et X hX
    have hsc' : Odd sc := by
      obtain ⟨c, rfl⟩ := hdvd
      rw [Nat.mul_div_cancel_left c (NeZero.pos L)] at hodd
      exact hL.mul hodd
    have hA := mem_gaugeDomain_pullbackEquiv_symm_translate_half_pow (k := 0) (M := sc) hNK
      (by rw [pow_zero, one_mul]) hsc' h𝒜
    have hC := mem_differenceDomain_pullbackEquiv_symm_blockSymm
      (fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)) h𝒞
    have k2 : ∀ Z C, Et Z (pullback ψ.toFun ψ.dirs ψ.sign
        (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 C) = _ := fun Z C ↦
      localDeterminantZero_levelZeroOperator_pullback_translate_half hL hdvd hodd _ _ ρ _ e _ _ _
        Z C
    have k3 : ∀ Z C, symmetrizedTerm (Et Z) (pullback ψ.toFun ψ.dirs ψ.sign
        (fun μ ↦ torusCast (L ^ 0 * (L * N')) (Pi.single μ 1)) 1 C) = _ := fun Z C ↦
      symmetrizedTerm_comp_eq (fun D ↦ map_neg _ D) (fun D ↦ (star_pullback _ _ _ _ _ D).symm)
        (k2 Z) C
    have k3' : ∀ Z D, symmetrizedTerm (Et Z) D = _ := fun Z D ↦
      (congrArg (symmetrizedTerm (Et Z)) ((ψ.pullbackEquiv ℂ 1).apply_symm_apply D)).symm.trans
        (k3 Z _)
    have hT₁ : (ψ.pullbackEquiv ℂ 1).symm (𝒜 + 𝒞 + Bχ) = (ψ.pullbackEquiv ℂ 1).symm 𝒜 +
        (ψ.pullbackEquiv ℂ 1).symm 𝒞 +
          fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ) := by
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) rfl ((ψ.pullbackEquiv ℂ 1).symm_apply_apply _)
    have hT₀ : (ψ.pullbackEquiv ℂ 1).symm (𝒞 + Bχ) = (ψ.pullbackEquiv ℂ 1).symm 𝒞 +
        fun b ↦ ((seam (n := fun _ ↦ L ^ 0 * (L * N')) α b : ℝ) : ℂ) := by
      rw [map_add]
      exact congrArg₂ (· + ·) rfl ((ψ.pullbackEquiv ℂ 1).symm_apply_apply _)
    rw [k3' X, k3' X, hT₁, hT₀]
    exact (H CF CPph γw hγw hCF).1 N' m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM hLM hoddM h13 e he
      he₀ hv heε hgain hℓ θ _ _ hA hC α X hX
  · intro ψ Φ Bχ βc ψc Pc Gc Sc Et X hX
    have hMo := (LatticeGauge.dvd_odd_div_pow_of_mul_pow_dvd hL hdvd hodd).2.2
    have hks : L ^ k₀ ∣ sc := (dvd_mul_left (L ^ k₀) L).trans hdvd
    have hscM : sc = L ^ k₀ * (sc / L ^ k₀) := (Nat.mul_div_cancel' hks).symm
    have hsc' : Odd sc := by
      rw [hscM]
      exact hL.pow.mul hMo
    have hA := mem_gaugeDomain_pullbackEquiv_symm_translate_half_pow (M := sc / L ^ k₀) hNK hscM
      hsc' h𝒜
    have hC := mem_differenceDomain_pullbackEquiv_symm_blockSymm
      (fun _ : Fin 3 ↦ ((sc / 2 : ℕ) : ℤ)) h𝒞
    have k2 : ∀ Z C, Et Z (pullback ψ.toFun ψ.dirs ψ.sign
        (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1 C) = _ := fun Z C ↦
      localDeterminantC_translate_half hL hdvd hodd _ _ ρ _ _ _ _ e _ Z C
    have k3 : ∀ Z C, symmetrizedTerm (Et Z) (pullback ψ.toFun ψ.dirs ψ.sign
        (fun μ ↦ torusCast (L ^ k₀ * (L * N')) (Pi.single μ 1)) 1 C) = _ := fun Z C ↦
      symmetrizedTerm_comp_eq (fun D ↦ map_neg _ D) (fun D ↦ (star_pullback _ _ _ _ _ D).symm)
        (k2 Z) C
    have k3' : ∀ Z D, symmetrizedTerm (Et Z) D = _ := fun Z D ↦
      (congrArg (symmetrizedTerm (Et Z)) ((ψ.pullbackEquiv ℂ 1).apply_symm_apply D)).symm.trans
        (k3 Z _)
    have hT₁ : (ψ.pullbackEquiv ℂ 1).symm (𝒜 + 𝒞 + Bχ) = (ψ.pullbackEquiv ℂ 1).symm 𝒜 +
        (ψ.pullbackEquiv ℂ 1).symm 𝒞 +
          fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ) := by
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) rfl ((ψ.pullbackEquiv ℂ 1).symm_apply_apply _)
    have hT₀ : (ψ.pullbackEquiv ℂ 1).symm (𝒞 + Bχ) = (ψ.pullbackEquiv ℂ 1).symm 𝒞 +
        fun b ↦ ((seam (n := fun _ ↦ L ^ k₀ * (L * N')) α b : ℝ) : ℂ) := by
      rw [map_add]
      exact congrArg₂ (· + ·) rfl ((ψ.pullbackEquiv ℂ 1).symm_apply_apply _)
    rw [k3' X, k3' X, hT₁, hT₀]
    exact (H CF CPph γw hγw hCF).2 N' k₀ hk₀ m hm0 hm1 sc K hNK hdvd hodd hN3 hsc hM hLM hoddM h13
      e he he₀ hv heε hgain hℓ θ _ _ hA hC α X hX

end AffineSignedPerm
