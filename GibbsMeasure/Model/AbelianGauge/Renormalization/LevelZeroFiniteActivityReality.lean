/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFluctuationFieldReality
public import GibbsMeasure.Model.AbelianGauge.Renormalization.LevelZeroFiniteActivity
public import GibbsMeasure.Model.AbelianGauge.Renormalization.ChamberFluctuationLogarithmReality

/-!
# The reality of the level-zero first vertex and of the level-zero finite activity

NLM1, proof of prop:rgnl-symmetries, the reality part (QED3.tex 31a47c5 l.12356–12386), at the
first level `k = 0`: the reality map `𝐊 = conj ∘ map (chamberReality ϰ)` of the activity legs
(`𝐊 ψ = ϰ ψ`, `𝐊 ψ̄ = ϰ ψ̄`, the same rule on the Hölder legs; RN1 §2.2, `ϰ = γ₅ 𝖢`,
l.8530–8537), extended to the fluctuation generators by `U = 1 ⊗ ϰ` (l.12293–12299), carries the
level-zero finite activity `F(Y)` at the connection pair `-ζ̄` and the photon field of the
reflected box point to `F(Y)` at `ζ`. At `k = 0` there is no incoming activity and no `Ψ`
(l.10975–10976, l.11559–11561): the first family is the first-step vertex `𝒱_0(Z(s'), □)` of
eq:rg-step-first-vertex (l.10998–11007), whose reality `𝐊 𝒱_0(-Z̄, □) = 𝒱_0(Z, □)` is the last
line of eq:rg-step-first-vertex-symmetries (prop:rg-step-first-vertex, l.11036; proof
l.11107–11114: `ϰᵀ M̄₃(x) ϰ = M₃(x)`, `conj (e^{±iq(-Z̄)} - 1) = e^{±iqZ} - 1`): every term of
`𝒱_0` is `h_{αβ}(e^{iqZ} - 1) ψ̄_α ψ_β` (or with a Hölder leg) for a real hopping block
`h = (w/2)(ρ - Σ_μ d_μ γ_μ)`.

## Main results

* `Extraction.mapRingHom_map_sum_smul_gen_mul_gen`: for a linear map `S` of the generators that
  acts on two spin-indexed families of generators by the same spin matrix `K`,
  `conj ∘ map S` carries the bilinear `Σ_{αβ} c_{αβ} e_{a α} e_{b β}` to the bilinear of
  `K̄ᵀ c̄ K̄`.
* `AffineSignedPerm.mapRingHom_map_firstVertex_of_spin`: the first vertex at the link field `z̄`
  is carried to the vertex at `z` when the four generator families transform by `K` and
  `K̄ᵀ h̄ K̄ = h` for every hopping block.
* `mapRingHom_map_chamberReality_firstVertex_neg_star`,
  `mapRingHom_map_chamberReality_levelZeroFirstFamily_neg_star`: the chamber instances at RN1's
  `ϰ` and the level-zero generators: `𝐊 𝒱_0(e^{iq(-Z̄)}, S) = 𝒱_0(e^{iqZ}, S)` and
  `𝐊 G_i(σ, X; Z') = G_i(σ, X; Z)` when `Z'(σ') = -Z̄(σ')`. No other hypothesis.
* `mapRingHom_map_chamberReality_localInteraction`: `𝐊` on the level-zero local terms
  `F(X) - [|X| = 1] m ⟨ψ̄, ψ⟩_X` for a real mass (the mass form is real, `ϰ` monomial with entries
  `±1`).
* `mapSemilinear_star_map_levelZeroFiniteActivity_neg_star`: the vertex identity of the level-zero
  `F(Y)` under the reality map (`map_finiteActivity_of_vertex` at the antilinear `𝐊`) at the
  chamber data, the source's phase map and a real mass: the identity substitution, the first
  families, the shift `W_0^#` (`star_pairMap_pairMap_levelZeroFluctuationField_chamber_neg_star`)
  and the local terms are intertwined. Hypothesis: the photon fields satisfy `Z'(σ') = -Z̄(σ')` at
  real `σ'` (the reflected box point; `weakenedBasisFluctuation_piCongrRight_iccNeg_eq_neg_star`).

## References

* [NL1] *Nonlinear renormalization step* (QED3.tex at 31a47c5), prop:rgnl-symmetries, proof
  (l.12279–12386); eq:rg-step-first-vertex (l.10998–11007), prop:rg-step-first-vertex
  (l.11018–11114); l.11552–11579 (`F` at `k = 0`).
* [RN1] *Renormalization step*, §2.1–2.2 (QED3.tex l.8526–8644).
-/

@[expose] public section

noncomputable section

open Finset Function Matrix ExteriorAlgebra LatticeGauge LatticeGauge.Abelian CubicalCell
  Parametrix ChamberDirac AffineSignedPerm
open scoped Kronecker

namespace AbelianGauge.Extraction

section BilinearReality

variable {G s : Type*} [LinearOrder G] [Finite G] [Fintype s]

/-- **The reality map on a spin bilinear**: if a linear map `S` of the generators acts on two
families `a, b : s → G` by the same spin matrix `K` (`S e_{a α} = Σ_γ K_{αγ} e_{a γ}`, likewise
for `b`), then `conj ∘ map S` carries `Σ_{αβ} c_{αβ} e_{a α} e_{b β}` to
`Σ_{αβ} (K̄ᵀ c̄ K̄)_{αβ} e_{a α} e_{b β}` (the generators `e_g` are fixed by the coefficient
conjugation, `mapRingHom_ι_basisFun`). -/
theorem mapRingHom_map_sum_smul_gen_mul_gen (S : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (K : Matrix s s ℂ)
    {a b : s → G} (ha : ∀ α, S (Pi.single (a α) 1) = ∑ γ, K α γ • Pi.single (a γ) 1)
    (hb : ∀ β, S (Pi.single (b β) 1) = ∑ δ, K β δ • Pi.single (b δ) 1) (c : s → s → ℂ) :
    mapRingHom (starRingEnd ℂ) (map S (∑ α, ∑ β, c α β • (gen (a α) * gen (b β)))) =
      ∑ α, ∑ β, ((K.map (starRingEnd ℂ))ᵀ * Matrix.of (fun α β ↦ starRingEnd ℂ (c α β)) *
        K.map (starRingEnd ℂ)) α β • (gen (a α) * gen (b β)) := by
  have hι : ∀ g : G, mapRingHom (starRingEnd ℂ) (ι ℂ (Pi.single g 1 : G → ℂ)) =
      ι ℂ (Pi.single g 1 : G → ℂ) := fun g ↦ by
    simpa only [Pi.basisFun_apply] using mapRingHom_ι_basisFun (starRingEnd ℂ) g
  have hg : ∀ {f : s → G}, (∀ α, S (Pi.single (f α) 1) = ∑ γ, K α γ • Pi.single (f γ) 1) →
      ∀ α, mapRingHom (starRingEnd ℂ) (map S (gen (f α))) =
        ∑ γ, starRingEnd ℂ (K α γ) • gen (f γ) := fun hf α ↦ by
    simp only [gen, map_apply_ι, hf, map_sum, map_smul, mapRingHom_smul, hι]
  have hre : ∀ F : s → s → s → s → ExteriorAlgebra ℂ (G → ℂ),
      ∑ α, ∑ β, ∑ γ, ∑ δ, F α β γ δ = ∑ γ, ∑ δ, ∑ β, ∑ α, F α β γ δ := fun F ↦
    calc ∑ α, ∑ β, ∑ γ, ∑ δ, F α β γ δ = ∑ α, ∑ γ, ∑ δ, ∑ β, F α β γ δ :=
          Finset.sum_congr rfl fun α _ ↦ Finset.sum_comm.trans
            (Finset.sum_congr rfl fun γ _ ↦ Finset.sum_comm)
      _ = ∑ γ, ∑ δ, ∑ α, ∑ β, F α β γ δ := Finset.sum_comm.trans
            (Finset.sum_congr rfl fun γ _ ↦ Finset.sum_comm)
      _ = ∑ γ, ∑ δ, ∑ β, ∑ α, F α β γ δ :=
          Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦ Finset.sum_comm
  simp only [map_sum, map_smul, map_mul, mapRingHom_smul, hg ha, hg hb, Finset.sum_mul_sum,
    smul_mul_smul_comm, Finset.smul_sum, smul_smul]
  simp only [Matrix.mul_apply, transpose_apply, Matrix.map_apply, Matrix.of_apply,
    Finset.sum_mul, Finset.sum_smul]
  refine (hre _).trans (Finset.sum_congr rfl fun γ _ ↦ Finset.sum_congr rfl fun δ _ ↦
    Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun α _ ↦ ?_)
  congr 1
  ring

end BilinearReality

end AbelianGauge.Extraction

namespace AffineSignedPerm

open AbelianGauge.Extraction

section VertexReality

variable {n : ℕ} {X : Type*} [AddCommGroup X] {s : Type*}
  [DecidableEq s] [Fintype s] (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ)
  (w : Fin (n + 2) → ℝ) (ρ : ℝ) {G : Type*} [LinearOrder G] [Finite G]
  (ψ ψb χ χb : (X × SignedPerm (Fin (n + 1))) × s → G)

/-- **The first vertex under a spin reality map** (the reality line of
eq:rg-step-first-vertex-symmetries, QED3.tex 31a47c5 l.11036, proof l.11107–11114, for the vertex
eq:rg-step-first-vertex, l.10998–11007, at any generator families; reduction to the spin matrix
`K`): if a linear map
`S` of the generators acts on each of the four generator families `ψ, ψ̄, χ, χ̄` of a chamber site
by the same spin matrix `K`, `K̄ᵀ h̄ K̄ = h` for every hopping block `h`, the site measure `ν` is
real and `z' = z̄`, then `conj ∘ map S` carries `𝒱(z', S_x)` to `𝒱(z, S_x)`: every term
`h_{αβ}(z_x - 1) ψ̄_α (ψ_β + χ_β)` is a spin bilinear (`mapRingHom_map_sum_smul_gen_mul_gen`), and
`conj (z̄_x - 1) = z_x - 1` (`bondPhaseC_star`). -/
theorem mapRingHom_map_firstVertex_of_spin (S : (G → ℂ) →ₗ[ℂ] (G → ℂ)) (K : Matrix s s ℂ)
    (hψ : ∀ x α, S (Pi.single (ψ (x, α)) 1) = ∑ β, K α β • Pi.single (ψ (x, β)) 1)
    (hψb : ∀ x α, S (Pi.single (ψb (x, α)) 1) = ∑ β, K α β • Pi.single (ψb (x, β)) 1)
    (hχ : ∀ x α, S (Pi.single (χ (x, α)) 1) = ∑ β, K α β • Pi.single (χ (x, β)) 1)
    (hχb : ∀ x α, S (Pi.single (χb (x, α)) 1) = ∑ β, K α β • Pi.single (χb (x, β)) 1)
    (hK : ∀ r i, (K.map (starRingEnd ℂ))ᵀ * (bondHopping γ w ρ r i).map (starRingEnd ℂ) *
      K.map (starRingEnd ℂ) = bondHopping γ w ρ r i)
    {ν : ℂ} (hν : starRingEnd ℂ ν = ν) {z z' : CubicalCell X (Fin (n + 1)) 1 → ℂ}
    (hz : ∀ l, z' l = starRingEnd ℂ (z l)) (Sx : Finset (X × SignedPerm (Fin (n + 1)))) :
    mapRingHom (starRingEnd ℂ) (map S (firstVertex p γ w ρ ψ ψb χ χb ν z' Sx)) =
      firstVertex p γ w ρ ψ ψb χ χb ν z Sx := by
  have hz' : z' = star z := funext fun l ↦ (hz l).trans rfl
  have hph : ∀ y : X × SignedPerm (Fin (n + 1)),
      starRingEnd ℂ (bondPhaseC p z' y (Fin.last (n + 1)) - 1) =
        bondPhaseC p z y (Fin.last (n + 1)) - 1 := fun y ↦ by
    rw [hz', bondPhaseC_star, map_sub, map_one, Complex.star_def, Complex.conj_conj]
  have hc : ∀ (r : SignedPerm (Fin (n + 1))) (c c' : ℂ), starRingEnd ℂ c' = c →
      (K.map (starRingEnd ℂ))ᵀ * Matrix.of (fun α β ↦
          starRingEnd ℂ (bondHopping γ w ρ r (Fin.last (n + 1)) α β * c')) *
        K.map (starRingEnd ℂ) =
      Matrix.of fun α β ↦ bondHopping γ w ρ r (Fin.last (n + 1)) α β * c := fun r c c' h ↦ by
    have e : Matrix.of (fun α β ↦
        starRingEnd ℂ (bondHopping γ w ρ r (Fin.last (n + 1)) α β * c')) =
        c • (bondHopping γ w ρ r (Fin.last (n + 1))).map (starRingEnd ℂ) := by
      ext α β
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul, h]
      ring
    rw [e, Matrix.mul_smul, Matrix.smul_mul, hK]
    ext α β
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  unfold firstVertex
  rw [map_smul, mapRingHom_smul, map_div₀, map_ofNat, hν, map_sum, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [mul_add, add_mul, smul_add, Finset.sum_add_distrib, map_add]
  rw [mapRingHom_map_sum_smul_gen_mul_gen S K (hψb x) (hψ x),
    mapRingHom_map_sum_smul_gen_mul_gen S K (hψb x) (hχ x),
    mapRingHom_map_sum_smul_gen_mul_gen S K (hψb x) (hψ x),
    mapRingHom_map_sum_smul_gen_mul_gen S K (hχb x) (hψ x),
    hc x.2 _ _ (hph x), hc (chamberNeighbor p x (Fin.last (n + 1))).2 _ _
      (hph (chamberNeighbor p x (Fin.last (n + 1))))]
  simp only [Matrix.of_apply]

end VertexReality

end AffineSignedPerm

namespace AbelianGauge

open Extraction

section LevelZeroVertex

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K']

omit [NeZero N] [NeZero K] [NeZero K'] in
/-- The reality map of the chamber legs acts on the ordinary and the Hölder legs of one chamber
site by the spin matrix `ϰ̄` (`legSpinSubst_one_single`). -/
theorem chamberReality_single_inl [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))]
    (κ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (ω : Fin 2)
    (x : ChamberSite N) (α : Fin 2 ⊕ Fin 2) :
    chamberReality (N := N) (sc := sc) κ (Pi.single (toLex (Sum.inl (x, α), ω)) 1) =
      ∑ β, κ.map star α β • Pi.single (toLex (Sum.inl (x, β), ω)) 1 := by
  rw [chamberReality, legSpinSubst_one_single]
  fin_cases ω <;> rfl

omit [NeZero N] [NeZero K] [NeZero K'] in
/-- The reality map of the chamber legs on a Hölder leg: the spin matrix `ϰ̄`. -/
theorem chamberReality_single_inr [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))]
    (κ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℂ) (ω : Fin 2)
    (r : HolderPair N sc) (α : Fin 2 ⊕ Fin 2) :
    chamberReality (N := N) (sc := sc) κ (Pi.single (toLex (Sum.inr (r, α), ω)) 1) =
      ∑ β, κ.map star α β • Pi.single (toLex (Sum.inr (r, β), ω)) 1 := by
  rw [chamberReality, legSpinSubst_one_single]
  fin_cases ω <;> rfl

omit [NeZero K] [NeZero K'] in
/-- **`ϰᵀ h̄ ϰ = h` for the chamber hopping blocks** (QED3.tex 31a47c5 l.11110,
`ϰᵀ M̄₃(x) ϰ = M₃(x)`, at every bond; RN1's `ϰ = γ₅ (i γ₂)`: `ϰᵀ = ϰ`, `ϰϰ = 1`, `ϰ γ̄_μ ϰ = γ_μ`,
`chamberReality_spec`; the weights and `ρ` are real). -/
theorem chamberReality_conj_bondHopping (w : Fin 4 → ℝ) (ρ : ℝ) (r : SignedPerm (Fin 3))
    (i : Fin 4) :
    (((chamberGammaFive * (Complex.I • chamberGamma 1)).map star).map (starRingEnd ℂ))ᵀ *
        (bondHopping chamberGamma w ρ r i).map (starRingEnd ℂ) *
        ((chamberGammaFive * (Complex.I • chamberGamma 1)).map star).map (starRingEnd ℂ) =
      bondHopping chamberGamma w ρ r i := by
  obtain ⟨h1, hμ, -, -, hϰt⟩ := chamberReality_spec
  have e : ((chamberGammaFive * (Complex.I • chamberGamma 1)).map star).map (starRingEnd ℂ) =
      chamberGammaFive * (Complex.I • chamberGamma 1) := by
    ext a b
    simp
  rw [e, hϰt, map_conj_bondHopping, mul_bondHopping_mul w ρ h1]
  exact congrArg (fun g ↦ bondHopping g w ρ r i) (funext hμ)

omit [NeZero K] [NeZero K'] in
/-- **[NL1, eq:rg-step-first-vertex-symmetries, `𝐊 𝒱_0(-Z̄, □) = 𝒱_0(Z, □)`]** (QED3.tex
31a47c5 l.11036, proof l.11107–11114, for the vertex `𝒱_0` of eq:rg-step-first-vertex,
l.10998–11007, on any set of chamber sites): at the chamber spin matrices and the level-zero
generators (ordinary legs `ψ, ψ̄`, Hölder legs `χ, χ̄` of the pairs `(x, x^{(3)})`), the reality
map `𝐊 = conj ∘ map (chamberReality ϰ)` of RN1's `ϰ = γ₅ (i γ₂)` carries the vertex at the link
field of `-Z̄` to the vertex at the link field of `Z`, at the real site measure `1/48`, for every
lattice embedding, every set of chamber sites and every complex cell field `Z`. No hypothesis. -/
theorem mapRingHom_map_chamberReality_firstVertex_neg_star
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))] (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N))
    (w : Fin 4 → ℝ) (ρ q : ℝ) (Zc : CubicalCell (Fin 3 → ZMod N) (Fin 3) 1 → ℂ)
    (Sx : Finset (ChamberSite N)) :
    mapRingHom (starRingEnd ℂ) (map (chamberReality (chamberGammaFive *
        (Complex.I • chamberGamma 1)))
      (firstVertex p chamberGamma w ρ
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1))
        (fun a ↦ pairGen (sc := sc) 0 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2))
        (fun a ↦ pairGen (sc := sc) 1 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2)) (1 / 48)
        (expLinkC q (-star Zc)) Sx)) =
      firstVertex p chamberGamma w ρ
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1))
        (fun a ↦ pairGen (sc := sc) 0 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2))
        (fun a ↦ pairGen (sc := sc) 1 (a.1, chamberNeighbor p a.1 (Fin.last 3), a.2)) (1 / 48)
        (expLinkC q Zc) Sx := by
  refine mapRingHom_map_firstVertex_of_spin p chamberGamma w ρ _ _ _ _ _
    ((chamberGammaFive * (Complex.I • chamberGamma 1)).map star) ?_ ?_ ?_ ?_
    (chamberReality_conj_bondHopping w ρ) (by simp only [map_div₀, map_one, map_ofNat]) ?_ Sx
  · exact fun x α ↦ chamberReality_single_inl _ 0 x α
  · exact fun x α ↦ chamberReality_single_inl _ 1 x α
  · exact fun x α ↦ chamberReality_single_inr _ 0 _ α
  · exact fun x α ↦ chamberReality_single_inr _ 1 _ α
  · intro l
    rw [expLinkC_neg_star]

omit [NeZero K] [NeZero K'] in
/-- **[NL1, reality of the first families] at `k = 0`** (QED3.tex 31a47c5 l.12358–12385 with
l.11559–11561, `G₁ = 𝒱_0(Z(s'), □)`, `G₂ = G₃ = 0`): at the chamber data, if the photon fields
satisfy `Z'(σ') = -Z̄(σ')` at the photon parameters `σ'` of the vertex `σ`, then
`𝐊 G_i(σ, X; Z') = G_i(σ, X; Z)` for the reality map `𝐊 = conj ∘ map (chamberReality ϰ)`, every
`i`, every polymer `X`. -/
theorem mapRingHom_map_chamberReality_levelZeroFirstFamily_neg_star
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (q : ℝ)
    (Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) (i : Fin 3) (X : Finset (Fin 3 → ZMod K))
    (σ : (((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K')) ⊕ (Fin 3 → ZMod K)) → ℂ)
    (hZ : Zf' (fun j ↦ σ (.inl j)) = -star (Zf fun j ↦ σ (.inl j))) :
    mapRingHom (starRingEnd ℂ) (map (chamberReality (chamberGammaFive *
        (Complex.I • chamberGamma 1)))
      (levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q Zf' i X σ)) =
      levelZeroFirstFamily (sc := sc) chamberGamma w ρ p q Zf i X σ := by
  have hA : (fun c ↦ Zf' (fun j ↦ σ (.inl j)) (LatticeLink.equivCubicalCell.symm c)) =
      -star fun c ↦ Zf (fun j ↦ σ (.inl j)) (LatticeLink.equivCubicalCell.symm c) := by
    rw [hZ]
    rfl
  fin_cases i
  · by_cases hX : X.card = 1
    · simp only [levelZeroFirstFamily, Fin.zero_eta, Matrix.cons_val_zero, hX, ↓reduceIte]
      rw [hA]
      exact mapRingHom_map_chamberReality_firstVertex_neg_star p w ρ q _ _
    · simp [levelZeroFirstFamily, hX]
  · simp [levelZeroFirstFamily]
  · simp [levelZeroFirstFamily]

omit [NeZero K] [NeZero K'] in
/-- **`𝐊` on the level-zero local terms** (QED3.tex 31a47c5 l.12414–12423 for the reality map, with
"`ϰᵀ ϰ = 1` preserves the mass form", l.12378–12379; the activity-leg form of
`mapRingHom_map_legSpinSubst_localInteraction_chamber`): for RN1's `ϰ = γ₅ (i γ₂)` (monomial with
entries `±1`), `𝐊 = conj ∘ map (chamberReality ϰ)` and a real mass `m̄ = m`, if `𝐊 F'(X) = F(X)` for
every `X`, then `𝐊 I'(X) = I(X)` for the local terms `I = F - [|X| = 1] m ⟨ψ̄, ψ⟩_X` on the
ordinary legs. -/
theorem mapRingHom_map_chamberReality_localInteraction
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))] {Cc : Type*} [DecidableEq Cc]
    (cube : ChamberSite N → Cc) (ν : ℝ) {m : ℂ} (hm : starRingEnd ℂ m = m)
    {F' F : Finset Cc → ExteriorAlgebra ℂ (ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)}
    (hF : ∀ X, mapRingHom (starRingEnd ℂ) (map (chamberReality
      (chamberGammaFive * (Complex.I • chamberGamma 1))) (F' X)) = F X)
    (X : Finset Cc) :
    mapRingHom (starRingEnd ℂ) (map (chamberReality
        (chamberGammaFive * (Complex.I • chamberGamma 1)))
        (localInteraction cube
          (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
          (fun a ↦ toLex (Sum.inl a, 1)) ν m F' X)) =
      localInteraction cube
        (fun a ↦ (toLex (Sum.inl a, 0) : ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2))
        (fun a ↦ toLex (Sum.inl a, 1)) ν m F X := by
  set π : Fin 2 ⊕ Fin 2 ≃ Fin 2 ⊕ Fin 2 :=
    (Equiv.sumComm (Fin 2) (Fin 2)).trans (Equiv.sumCongr (Equiv.swap 0 1) (Equiv.swap 0 1))
  have hκ : ∀ β γ : Fin 2 ⊕ Fin 2, γ ≠ π β →
      Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1) 0 β γ =
        0 := fun β γ h ↦ fromBlocks_zero_smul_pauli_one_eq_zero _ _ β γ h
  have hc : ∀ β : Fin 2 ⊕ Fin 2, starRingEnd ℂ
      ((Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1)
          0).map star β (π β) *
        (Matrix.fromBlocks 0 ((-Complex.I) • Matrix.pauli 1) (Complex.I • Matrix.pauli 1)
          0).map star β (π β)) = 1 := fun β ↦ by
    rw [Matrix.map_apply, star_fromBlocks_pauli_mul_self β, map_one]
  rw [chamberGammaFive_mul_smul_chamberGamma_one_eq_fromBlocks] at hF ⊢
  rw [chamberReality_eq_monomialSubst π hκ] at hF ⊢
  exact mapRingHom_map_monomialSubst_localInteraction _ _ π _ _ hc (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ ↦ rfl) ν hm hF X

end LevelZeroVertex

section LevelZeroActivity

variable {N K K' sc : ℕ} [NeZero N] [NeZero K] [NeZero K']

/-- **The vertex identity of the level-zero finite activity under the reality map** (NLM1, proof
of prop:rgnl-symmetries, eq:rgnl-reality-symmetry, QED3.tex 31a47c5 l.12286–12299 and
l.12358–12385, at `k = 0`, where there is no incoming activity and no `Ψ`, l.11559–11561): at the
chamber spin matrices, `Γ = γ₅`, RN1's `ϰ = γ₅ (i γ₂)`, the source's phase map
`τ = nestedPhaseMap p' L' k lift` and a real mass `m̄' = m'`, for photon fields with
`Z'(σ') = -Z̄(σ')` at real `σ'` (the reflected box point,
`weakenedBasisFluctuation_piCongrRight_iccNeg_eq_neg_star`):
`star_* ((U × S)_* F(Y; -ζ̄, Z')) = F(Y; ζ, Z)` for `U = (1 ⊗ ϰ̄)ᵀ` on both bars of the
fluctuation generators and `S = chamberReality ϰ` on the activity legs, for every lattice
embedding `p`, block map `β`, block side `ℓ`, mass, `b_L`, `q`, `α`, `L`, polymer set `𝒳`, pair
`ζ`, polymer `Y`. Every term of `F(Y)` is a value at real vertices (`map_finiteActivity_of_vertex`
at the antilinear `𝐊`); there the identity substitution, the first families
(`mapRingHom_map_chamberReality_levelZeroFirstFamily_neg_star`), the `W_0^#` shift
(`star_pairMap_pairMap_levelZeroFluctuationField_chamber_neg_star`) and the local terms
(`mapRingHom_map_chamberReality_localInteraction`) are intertwined. -/
theorem mapSemilinear_star_map_levelZeroFiniteActivity_neg_star
    [LinearOrder (ActivityLeg N sc (Fin 2 ⊕ Fin 2))] (w : Fin 4 → ℝ) (ρ : ℝ)
    (p : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) {B₀ : Type*} [DecidableEq B₀]
    (β : (Fin 3 → ZMod N) → B₀) (ℓ : ℕ) [NeZero ℓ] (m bL : ℝ)
    (p' : (Fin 3 → ℤ) →+ (Fin 3 → ZMod N)) (L' k : ℕ) (lift : (Fin 3 → ZMod N) → Fin 3 → ℤ)
    (q α : ℝ) (L : ℕ) {m' : ℂ} (hm' : starRingEnd ℂ m' = m')
    (Zf Zf' : ((Fin 3 → ZMod K) ⊕ (Fin 3 → ZMod K') → ℂ) →
      LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ)
    (hZ : ∀ σ', star σ' = σ' → Zf' σ' = -star (Zf σ')) (𝒳 : Finset (Finset (Fin 3 → ZMod K)))
    (ζ : (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ) × (LatticeLink (Fin 3 → ZMod N) (Fin 3) → ℂ))
    (Y : Finset (Fin 3 → ZMod K)) :
    mapSemilinear (starLinearEquiv ℂ : (((ChamberSite N × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ×
        (ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ)) ≃ₗ⋆[ℂ]
          (((ChamberSite N × (Fin 2 ⊕ Fin 2)) ×ₗ Fin 2 → ℂ) ×
            (ActivityLeg N sc (Fin 2 ⊕ Fin 2) ×ₗ Fin 2 → ℂ))).toLinearMap
      (map ((pairMap ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ
          (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ
          ((1 : Matrix (ChamberSite N) (ChamberSite N) ℂ) ⊗ₖ
            (chamberGammaFive * (Complex.I • chamberGamma 1)).map (starRingEnd ℂ))ᵀ).prodMap
          (chamberReality (chamberGammaFive * (Complex.I • chamberGamma 1))))
        (levelZeroFiniteActivity chamberGamma w ρ p β ℓ m chamberGammaFive bL
          (nestedPhaseMap p' L' k lift) q α L m' Zf' 𝒳 (-star ζ) Y)) =
      levelZeroFiniteActivity chamberGamma w ρ p β ℓ m chamberGammaFive bL
        (nestedPhaseMap p' L' k lift) q α L m' Zf 𝒳 ζ Y := by
  have hB0 : (-star ζ).1 + (-star ζ).2 = -star (ζ.1 + ζ.2) := by
    change -star ζ.1 + -star ζ.2 = -star (ζ.1 + ζ.2)
    rw [star_add, neg_add]
  have hreal : ∀ {ι : Type} (t : ι → ℂ), (∀ j, t j = 0 ∨ t j = 1) →
      ∀ j, starRingEnd ℂ (t j) = t j := fun t ht j ↦ by
    rcases ht j with h | h <;> simp [h]
  unfold levelZeroFiniteActivity
  rw [hB0]
  refine map_finiteActivity_of_vertex ((mapSemilinear _).comp (ExteriorAlgebra.map _).toRingHom) 𝒳
    _ _ _ _ _ _ 𝒳 _ _ _ _ _ _ Y (fun _ ↦ True) Set.univ (fun _ _ _ _ _ ↦ trivial) ?_ ?_
    (fun _ _ ↦ ⟨trivial, trivial⟩) ?_ ?_
  · intro X _ x
    rfl
  · intro X _ i X' _ P _ _ t ht _
    refine (mapSemilinear_star_map_prodMap_map_inr _ _ _).trans ?_
    congr 1
    rw [← mapRingHom_starRingEnd_eq]
    exact mapRingHom_map_chamberReality_levelZeroFirstFamily_neg_star w ρ p q Zf Zf' i X' t
      (hZ _ (funext fun j ↦ by
        rw [Pi.star_apply, Complex.star_def]
        exact hreal t ht (Sum.inl j)))
  · intro X _ P _ _ t ht _ x _
    have key := star_pairMap_pairMap_levelZeroFluctuationField_chamber_neg_star (sc := sc) w ρ p β
      ℓ m bL p' L' k lift q α L (ζ.1 + ζ.2) t
    have ht' : (fun c ↦ starRingEnd ℂ (t c)) = t := funext (hreal t ht)
    rw [ht'] at key
    exact mapSemilinear_star_map_prodMap_fluctuationShift _ key x
  · intro X _
    refine (mapSemilinear_star_map_prodMap_map_inr _ _ _).trans ?_
    congr 1
    rw [← mapRingHom_starRingEnd_eq]
    exact mapRingHom_map_chamberReality_localInteraction _ _ hm' (fun _ ↦ by simp) X

end LevelZeroActivity

end AbelianGauge
