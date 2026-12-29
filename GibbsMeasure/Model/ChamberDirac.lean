/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.Algebra.BigOperators.Fin
public import GibbsMeasure.Mathlib.AlgebraicTopology.CubicalCochain.Basic
public import GibbsMeasure.Mathlib.GroupTheory.SemidirectProduct
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Hopping
public import GibbsMeasure.Mathlib.LinearAlgebra.Matrix.Pauli
public import GibbsMeasure.Model.ChamberGraph
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The chamber Dirac matrix

The fermion of the chamber regularization of QED₃ lives on the chambers of the mirrors of `ℤᵈ`:
one site `g • v₀` for each affine signed permutation `g ∈ W = ℤᵈ ⋊ O(d, ℤ)`, and a bond of type
`i` from `g` to `g sᵢ` across each wall (`Model/ChamberGraph`). Over a quotient `p : ℤᵈ →+ X` of
the lattice (the torus `X = ℤᵈ ⧸ Γ` with `p` the quotient map, or `X = ℤᵈ` itself) the sites are
the pairs `(k, r) : X × SignedPerm (Fin d)` of a photon site and a linear part: `toChamberSite`
identifies them with the fermion sites modulo the translations in `ker p`
(`toChamberSite_eq_toChamberSite_iff`) and maps bonds to bonds
(`toChamberSite_mul_wallReflection`). This file owns the chamber Dirac matrix on these sites,
coupled to a `U(1)` link field, and the nonnegativity of its determinant.

## The formulas transcribed

From *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions* ([Q] §§2.2–2.3)
and its manuscript ([M] Def 2.4–2.8, Lemma 2.10). [Q]'s coordinates `x₁, x₂, x₃` are Lean's
`x 0, x 1, x 2` and its walls `0, 1, 2, 3` are `0, 1, 2, Fin.last 3`; `0 < ρ < 1`, `q > 0`,
`M ∈ ℝ`, `wᵢ > 0` in [Q], and the statements here need only real `ρ, M, wᵢ`.

* (2.9) Inward unit normals `n₀ = e₃`, `n₁ = (e₂ - e₃)/√2`, `n₂ = (e₁ - e₂)/√2`, `n₃ = -e₁`: here
  `wallNormal i / |wallNormal i|`.
* (2.10) Sites `𝕏 = W v₀`, neighbours `(g v₀)^{(i)} = g sᵢ v₀`; `x = k + r v₀` with `π(x) = k`;
  `x^{(i)} - x = -2 dᵢ r nᵢ`, so `(x^{(i)} - x)/|x^{(i)} - x| = -r nᵢ` (`bondDirection`,
  `mul_wallReflection_smul_sub_smul_eq`).
* (2.11) Standard weights `wᵢ = 48 |Πᵢ ∩ C̄₀|`, `(w₀, w₁, w₂, w₃) = (6, 6√2, 6√2, 6)`, with
  `∑ᵢ wᵢ nᵢ = 0`.
* (2.12) `γ_μ = diag(σ_μ, -σ_μ)` (Pauli `σ_μ`), `γ_v = ∑ v_μ γ_μ`, a Hermitian Clifford triple;
  `P_n^± = (1 ± γ_n)/2`; `γ_n γ_v γ_n = -γ_{r_n v}`, `r_n v = v - 2 (v · n) n`.
* (2.13) For an oriented bond `(x, x')` of type `i`: `U_A(x, x') = exp(i q A(π(x), π(x')))`,
  `w(x, x') = (wᵢ/2) (ρ - γ_{(x' - x)/|x' - x|})` (`bondPhase`, `bondHopping`).
* (2.14) `(𝒟_A ψ)(x) = M ψ(x) - ∑ᵢ w(x, x^{(i)}) U_A(x, x^{(i)}) ψ(x^{(i)})` (`chamberDirac`).
* (2.15) Lattice mass `m = M - (ρ/2) ∑ᵢ wᵢ`.
* (2.16)–(2.17) Torus `𝕋 = (Γ, χ)`, `ψ(x + g) = χ(g) ψ(x)`, `𝒟_A^𝕋` of dimension `192 V`; Berezin
  normalization `∫ ∏ₓ ∏_α ψ_α(x) ψ̄_α(x) = 1`, `∫ e^{-S_𝕋(A)} = det 𝒟_A^𝕋`,
  `Z_𝕋[G] = ∫_{Conf(Γ)} e^{-‖F‖²/2} ∫_𝕋 e^{-S_𝕋(A)} G d(A, z)`.
* Prop 2.2: `det 𝒟_A^𝕋 ≥ 0` and `‖𝒟_A^𝕋‖ ≤ |M| + ((1 + ρ)/2) ∑ᵢ wᵢ` for real `A, M`;
  `Re 𝒟_A^𝕋 = m + (ρ/2) ∇_A^* ∇_A`, `(∇_A ψ)(x, i) = √(wᵢ/2) (ψ(x) - U_A(x, x^{(i)}) ψ(x^{(i)}))`.
  Proof: `𝒟_A = M - (ρ/2) H_A + (1/2) J_A`, `H_A^* = H_A`, `J_A^* = -J_A`,
  `∇_A^* ∇_A = ∑ᵢ wᵢ - H_A`, and (2.18) `𝒟_A^𝕋 = diag(𝒟̄_A^𝕋, (𝒟̄_A^𝕋)^*)`,
  `det 𝒟_A^𝕋 = |det 𝒟̄_A^𝕋|²` — a determinant, not a Pfaffian.
* (2.19)–(2.21) As a Laurent polynomial in the link variables `u_b`, the coefficient of
  `∏_{b ∥ e_μ} u_b^{32}` in `det 𝒟_A^𝕋` is `C_*^V`, via six layers `y_μ = -v₁, -v₂, -v₃, v₃, v₂,
  v₁` of `8V` sites, upward bond types (2.20) `(2, 1, 0, 1, 2, 3)`,
  `det w(x, x^↑) = (w_{i_k}/2)⁴ (1 - ρ²)²`, and
  `C_* = (w₀/2)^32 (w₁/2)^64 (w₂/2)^64 (w₃/2)^32 (1 - ρ²)^96 > 0`, independent of `M`.
* Prop 2.3, (2.22): `r_q^{3V} e^{-6 r_q² V} C_*^V ≤ Z_𝕋[1] ≤ (r_q C_q)^{3V}
  (|M| + ((1 + ρ)/2) ∑ᵢ wᵢ)^{192V}`, `r_q = 2π/q`.

## Lean objects

The link field is a `U(1)` field `u : CubicalCell X (Fin d) 1 → Circle` on the photon links, and
[Q]'s `U_A` is `u = fun b ↦ Circle.exp (q * A b)`. The spin matrices are any family
`γ : Fin d → Matrix s s ℂ`: [Q]'s `𝒟_A` is `γ = fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)` on
`s = Fin 2 ⊕ Fin 2`, and `𝒟̄_A` is `γ = σ`. The chamber Dirac matrix is
`chamberDirac p γ w ρ M u = M • 1 - ∑ᵢ hoppingMatrix (chamberNeighbor p · i) (U(·, i) • w(·, i))`.

## Main results

* `finite_support_chamberDirac_row`, `finite_support_chamberDirac_column`,
  `finsum_chamberDirac_mul`, `finsum_mul_chamberDirac`: over any `X`, also infinite, the rows and
  columns of `𝒟` are finite, with the row formula (2.14) and the column formula.
* `conjTranspose_chamberDirac`: `𝒟_γᴴ = 𝒟_{-γ}` for Hermitian `γ` (reversing a bond inverts its
  phase, `bondPhase_chamberNeighbor`, and reverses its direction,
  `bondDirection_mul_wallReflection_right`).
* `reindex_chamberDirac_fromBlocks_neg` ((2.18)): `𝒟 = diag(𝒟̄, 𝒟̄ᴴ)`.
* `det_chamberDirac_fromBlocks_neg`, `det_chamberDirac_fromBlocks_neg_eq_normSq`,
  `det_chamberDirac_fromBlocks_neg_nonneg`, `det_chamberDirac_pauli_nonneg` ([Q] Prop 2.2,
  [M] Lemma 2.10): `det 𝒟 = (det 𝒟̄)⋆ det 𝒟̄ = |det 𝒟̄|² ≥ 0`, for every link field, real weights,
  `ρ` and `M`.
* `chamberDirac_add_conjTranspose_eq` ([Q] Prop 2.2): `𝒟 + 𝒟ᴴ = 2m + ρ ∇ᴴ∇`, with the bond
  transports `Tᵢ` self-adjoint unitaries; `posSemidef_chamberDirac_add_conjTranspose_sub`,
  `mul_re_dotProduct_le_re_dotProduct_chamberDirac_mulVec` ([M] Lemma 2.10):
  `Re ⟨v, 𝒟 v⟩ ≥ m ‖v‖²` for `ρ, wᵢ ≥ 0`.
* `l2_opNorm_chamberDirac_le`, `l2_opNorm_chamberDirac_pauli_le` ([Q] Prop 2.2):
  `‖𝒟‖ ≤ |M| + ((1 + |ρ|)/2) ∑ᵢ |wᵢ|` for a Hermitian Clifford family; `norm_det_chamberDirac_le`,
  `norm_det_chamberDirac_pauli_le`: `|det 𝒟| ≤ (|M| + ((1 + |ρ|)/2) ∑ᵢ |wᵢ|)^{192 V}`, the
  determinant factor of the upper bound in (2.22).
* `sum_wallNormal`, `sum_smul_bondDirection` ((2.11)): `∑ᵢ nᵢ = 0`, so the standard weights
  balance the bond directions; `chamberDirac_eq_smul_one_add_sum` ((2.15)): then
  `(𝒟 ψ)(x) = m ψ(x) + ∑ᵢ w(x, x^{(i)}) (ψ(x) - U(x, x^{(i)}) ψ(x^{(i)}))`, `m` the lattice mass.
* `det_chamberDirac_exp_add_coboundary`, `det_chamberDirac_of_bondPhase_eq`: gauge invariance,
  `det 𝒟_{A + dχ} = det 𝒟_A`; `det_chamberDirac_translate`: translation invariance.

## Owed

* The boundary character `χ` of [Q]'s torus `(Γ, χ)`: after a choice of representatives it is a
  `±1` factor on the link field, so it is covered by the statements for every `u`; that
  identification of the matrices is not proved here. For the mirrors of split tori, the adapted
  character `χ(g₀) = -1` is realized by the background and gauge of a chamber mirror
  (`Model/ChamberDirac/Mirror`), and the reflection covariance of the chamber Dirac matrix
  (`γ_n` of (2.12)) is `Model/ChamberDirac/Reflection`.
* The extreme Laurent coefficient (2.19)–(2.21) (`C_*^V`, independent of `M`), hence the explicit
  lower bound of (2.22). The non-vanishing it serves (`det 𝒟 ≢ 0`, so `Z_𝕋[1] > 0`) is proved by
  the layer pencil in `Model/ChamberDirac/Determinant` (`exists_det_chamberDirac_ne_zero`), as is
  charge conjugation (`det_chamberDirac_inv`); the integrals of (2.22) are
  `Model/AbelianGauge/ChamberLaw`.
* Covariance under the signed permutations (spin intertwiners `γ_n γ_5`, (2.12)).

## References

* [Q] *The Field-Strength Osterwalder–Schrader Axioms for QED in Three Dimensions*, §§2.2–2.4.
* [M] its manuscript, Definitions 2.4–2.8 and Lemma 2.10.
-/

@[expose] public section

open Equiv Finset Function Matrix SemidirectProduct CubicalCell
open scoped ComplexOrder

namespace AffineSignedPerm

/-! ### Chamber sites over a quotient of the lattice -/

section Sites

variable {ι X : Type*} [AddCommGroup X]

/-- The right action of `g : AffineSignedPerm ι` on the **chamber sites**
`(k, r) : X × SignedPerm ι` over `X`, through `p : ℤ^ι →+ X`:
`(k, r) · g = (k + p (r • t_g), r g_R)`, `t_g` the translation part. It is the image of
`⟨k, r⟩ * g` (`toChamberSite_mul`). -/
def chamberAct (p : (ι → ℤ) →+ X) (x : X × SignedPerm ι) (g : AffineSignedPerm ι) :
    X × SignedPerm ι :=
  (x.1 + p (x.2 • translationPart g), x.2 * g.right)

@[simp]
theorem chamberAct_one (p : (ι → ℤ) →+ X) (x : X × SignedPerm ι) : chamberAct p x 1 = x := by
  simp [chamberAct]

theorem chamberAct_chamberAct (p : (ι → ℤ) →+ X) (x : X × SignedPerm ι)
    (g h : AffineSignedPerm ι) :
    chamberAct p (chamberAct p x g) h = chamberAct p x (g * h) := by
  simp only [chamberAct, translationPart_mul, smul_add, mul_smul, map_add, add_assoc, mul_right,
    mul_assoc]

/-- The chamber site over `X` of the fermion site `g • v₀`: its photon site `p (translationPart g)`
and its linear part `g.right`. -/
def toChamberSite (p : (ι → ℤ) →+ X) (g : AffineSignedPerm ι) : X × SignedPerm ι :=
  (p (translationPart g), g.right)

theorem translationPart_inl_mul (k : Multiplicative (ι → ℤ)) (g : AffineSignedPerm ι) :
    translationPart (inl k * g) = k.toAdd + translationPart g := by
  rw [translationPart_mul, translationPart_inl, right_inl, one_smul]

theorem toChamberSite_mul (p : (ι → ℤ) →+ X) (g h : AffineSignedPerm ι) :
    toChamberSite p (g * h) = chamberAct p (toChamberSite p g) h := by
  simp [toChamberSite, chamberAct, translationPart_mul]

/-- **The chamber sites over `X` are the fermion sites modulo the translations in `ker p`**: for
`X = ℤ^ι ⧸ Γ` and `p` the quotient map, two fermion sites have the same chamber site iff they
differ by a period. -/
theorem toChamberSite_eq_toChamberSite_iff (p : (ι → ℤ) →+ X) {g g' : AffineSignedPerm ι} :
    toChamberSite p g = toChamberSite p g' ↔
      ∃ k ∈ p.ker, inl (Multiplicative.ofAdd k) * g = g' := by
  constructor
  · intro h
    simp only [toChamberSite, Prod.mk.injEq] at h
    refine ⟨translationPart g' - translationPart g, by rw [AddMonoidHom.mem_ker, map_sub, h.1,
      sub_self], SemidirectProduct.ext ?_ (by rw [mul_right, right_inl, one_mul, h.2])⟩
    change translationPart (inl _ * g) = translationPart g'
    rw [translationPart_inl_mul, toAdd_ofAdd, sub_add_cancel]
  · rintro ⟨k, hk, rfl⟩
    simp [toChamberSite, translationPart_inl_mul, AddMonoidHom.mem_ker.1 hk]

theorem toChamberSite_surjective {p : (ι → ℤ) →+ X} (hp : Surjective p) :
    Surjective (toChamberSite (X := X) p) := fun x ↦ by
  obtain ⟨k, hk⟩ := hp x.1
  exact ⟨⟨Multiplicative.ofAdd k, x.2⟩, Prod.ext hk rfl⟩

end Sites

/-! ### Bonds -/

section Bonds

variable {n : ℕ} {X : Type*} [AddCommGroup X]

/-- The **neighbour of type `i`** of a chamber site over `X`: `x · s_i`, `s_i = wallReflection i`
(`toChamberSite_mul_wallReflection`). -/
def chamberNeighbor (p : (Fin (n + 1) → ℤ) →+ X) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) : X × SignedPerm (Fin (n + 1)) :=
  chamberAct p x (wallReflection i)

/-- The projection of the chamber graph onto the chamber sites over `X` maps bonds to bonds. -/
theorem toChamberSite_mul_wallReflection (p : (Fin (n + 1) → ℤ) →+ X)
    (g : AffineSignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    toChamberSite p (g * wallReflection i) = chamberNeighbor p (toChamberSite p g) i :=
  toChamberSite_mul p g _

/-- Bonds are undirected: the neighbour of type `i` of the neighbour of type `i` is the site. -/
@[simp]
theorem chamberNeighbor_chamberNeighbor (p : (Fin (n + 1) → ℤ) →+ X)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    chamberNeighbor p (chamberNeighbor p x i) i = x := by
  rw [chamberNeighbor, chamberNeighbor, chamberAct_chamberAct, wallReflection_mul_self,
    chamberAct_one]

theorem chamberNeighbor_involutive (p : (Fin (n + 1) → ℤ) →+ X) (i : Fin (n + 2)) :
    Involutive (chamberNeighbor p · i) :=
  fun x ↦ chamberNeighbor_chamberNeighbor p x i

theorem chamberNeighbor_snd (p : (Fin (n + 1) → ℤ) →+ X) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) : (chamberNeighbor p x i).2 = x.2 * (wallReflection i).right :=
  rfl

/-- A bond of type `≠ n + 1` stays over the photon site. -/
theorem chamberNeighbor_fst_of_ne (p : (Fin (n + 1) → ℤ) →+ X)
    (x : X × SignedPerm (Fin (n + 1))) {i : Fin (n + 2)} (hi : i ≠ Fin.last (n + 1)) :
    (chamberNeighbor p x i).1 = x.1 := by
  simp [chamberNeighbor, chamberAct, translationPart_wallReflection, hi]

/-- A bond of type `n + 1` at `(k, r)` lies over the photon link from `k` to `k + s • e μ`,
`μ = r.right 0`, `s = r.left μ` (so `r • e₀ = s • e μ`). -/
theorem chamberNeighbor_last_fst (p : (Fin (n + 1) → ℤ) →+ X)
    (x : X × SignedPerm (Fin (n + 1))) :
    (chamberNeighbor p x (Fin.last (n + 1))).1 =
      x.1 + ((x.2.left (x.2.right 0) : ℤ) • p (Pi.single (x.2.right 0) 1)) := by
  have h : (Pi.single (x.2.right 0) ((x.2.left (x.2.right 0) : ℤ)) : Fin (n + 1) → ℤ) =
      (x.2.left (x.2.right 0) : ℤ) • Pi.single (x.2.right 0) 1 := by
    ext j
    rcases eq_or_ne j (x.2.right 0) with rfl | hj <;> simp [*]
  rw [chamberNeighbor, chamberAct, translationPart_wallReflection, ite_eq_left rfl,
    SignedPerm.smul_single, Units.smul_def, smul_eq_mul, mul_one, h, map_zsmul]

/-- Chamber neighbours commute with the translations of the photon sites. -/
theorem chamberNeighbor_add_fst (p : (Fin (n + 1) → ℤ) →+ X) (x : X × SignedPerm (Fin (n + 1)))
    (a : X) (i : Fin (n + 2)) :
    chamberNeighbor p (x.1 + a, x.2) i =
      ((chamberNeighbor p x i).1 + a, (chamberNeighbor p x i).2) := by
  simp only [chamberNeighbor, chamberAct, add_right_comm]

end Bonds

/-! ### Bond phases, bond directions and hopping blocks -/

section Hopping

variable {n : ℕ} {X : Type*} [AddCommGroup X]

/-- The **phase** `U(x, x^{(i)})` of the bond of type `i` at `x` in a `U(1)` link field `u`. For
type `n + 1` it is the transporter along the photon link under the bond, from `k` to
`k + s • e μ` (`chamberNeighbor_last_fst`): `u (k, μ)` if `s = 1`, and `u (k - e μ, μ)⁻¹` if
`s = -1`. For the other types it is `1`: both ends lie over the same photon site. -/
noncomputable def bondPhase (p : (Fin (n + 1) → ℤ) →+ X)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x : X × SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) : Circle :=
  if i = Fin.last (n + 1) then
    if x.2.left (x.2.right 0) = 1 then u (linkEquiv (x.1, x.2.right 0))
    else (u (linkEquiv (x.1 - p (Pi.single (x.2.right 0) 1), x.2.right 0)))⁻¹
  else 1

theorem right_mul_wallReflection_last_right (r : SignedPerm (Fin (n + 1))) :
    (r * (wallReflection (Fin.last (n + 1))).right).right = r.right := by
  simp [wallReflection_last]

/-- Along a bond of type `n + 1` the sign `s = r.left (r.right 0)` is reversed. -/
theorem left_mul_wallReflection_last_right (r : SignedPerm (Fin (n + 1))) :
    (r * (wallReflection (Fin.last (n + 1))).right).left (r.right 0) = -r.left (r.right 0) := by
  simp [wallReflection_last, SignedPerm.mul_left_apply]

/-- **Reversing a bond inverts its phase**: `U(x', x) = U(x, x')⁻¹`. -/
theorem bondPhase_chamberNeighbor (p : (Fin (n + 1) → ℤ) →+ X)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) : bondPhase p u (chamberNeighbor p x i) i = (bondPhase p u x i)⁻¹ := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    have hr := right_mul_wallReflection_last_right x.2
    have hl := left_mul_wallReflection_last_right x.2
    simp only [bondPhase, ite_true, chamberNeighbor_last_fst, chamberNeighbor_snd, hr, hl]
    rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with h | h <;> rw [h]
    · simp [show (-1 : ℤˣ) ≠ 1 by decide]
    · simp [show (-1 : ℤˣ) ≠ 1 by decide, sub_eq_add_neg]
  · simp [bondPhase, hi]

/-- Bond phases commute with the translations of the photon sites. -/
theorem bondPhase_translate (p : (Fin (n + 1) → ℤ) →+ X)
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle)
    (x : X × SignedPerm (Fin (n + 1))) (a : X) (i : Fin (n + 2)) :
    bondPhase p (fun c ↦ u ⟨c.site + a, c.dirs⟩) x i = bondPhase p u (x.1 + a, x.2) i := by
  simp only [bondPhase, linkEquiv_apply, sub_add_eq_add_sub]

/-- The reflection in a wall reverses its normal. -/
theorem wallReflection_right_smul_wallNormal (i : Fin (n + 2)) :
    (wallReflection i).right • (fun μ ↦ (wallNormal i μ : ℝ)) =
      -fun μ ↦ (wallNormal i μ : ℝ) := by
  have h := intCast_two_div_mul_dotProduct_self (wallNormal_dotProduct_self_dvd i)
  rw [wallReflection_eq_mirrorReflection]
  change SignedPerm.reflection (wallNormal i) (wallNormal_dotProduct_self_dvd i) • _ = _
  rw [SignedPerm.reflection_smul, h, two_smul, sub_add_cancel_left]

theorem intCast_wallNormal_dotProduct_self_pos (i : Fin (n + 2)) :
    (0 : ℝ) < ((wallNormal i ⬝ᵥ wallNormal i : ℤ) : ℝ) := by
  rcases dotProduct_self_eq_one_or_two (wallNormal_dotProduct_self_dvd i) with h | h <;>
    rw [h] <;> norm_num

/-- The **unit vector of a bond**, `(x^{(i)} - x) / |x^{(i)} - x| = -r n̂_i` for the bond of type
`i` at a site with linear part `r`, `n̂_i = n_i / |n_i|` the unit inward normal of wall `i`. It
does not depend on the base point (`mul_wallReflection_smul_sub_smul_eq`). -/
noncomputable def bondDirection (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    Fin (n + 1) → ℝ :=
  -((√((wallNormal i ⬝ᵥ wallNormal i : ℤ) : ℝ))⁻¹ • (r • fun μ ↦ (wallNormal i μ : ℝ)))

/-- **Reversing a bond reverses its direction.** -/
theorem bondDirection_mul_wallReflection_right (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondDirection (r * (wallReflection i).right) i = -bondDirection r i := by
  rw [bondDirection, bondDirection, mul_smul, wallReflection_right_smul_wallNormal, smul_neg,
    smul_neg]

theorem bondDirection_dotProduct_self (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondDirection r i ⬝ᵥ bondDirection r i = 1 := by
  have hN := intCast_wallNormal_dotProduct_self_pos i
  rw [bondDirection, neg_dotProduct, dotProduct_neg, neg_neg, dotProduct_smul, smul_dotProduct,
    SignedPerm.dotProduct_smul_smul, intCast_dotProduct_intCast, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hN.le, inv_mul_cancel₀ hN.ne']

/-- **The bond direction is the unit vector of the bond** for every base point `v`:
`(g s_i) • v - g • v = (φ_i(v) |n_i|) • bondDirection g.right i`, with `φ_i = wallFunctional i`
positive on the fundamental chamber (`mem_fundamentalChamber_iff`) and
`bondDirection_dotProduct_self`. This is the direction `(x' - x) / |x' - x|` of (2.13). -/
theorem mul_wallReflection_smul_sub_smul_eq (g : AffineSignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) (v : Fin (n + 1) → ℝ) :
    (g * wallReflection i) • v - g • v =
      (wallFunctional i v * √((wallNormal i ⬝ᵥ wallNormal i : ℤ) : ℝ)) •
        bondDirection g.right i := by
  have hs := (Real.sqrt_pos.2 (intCast_wallNormal_dotProduct_self_pos i)).ne'
  rw [mul_wallReflection_smul_sub_smul, bondDirection, smul_neg, smul_smul, mul_assoc,
    mul_inv_cancel₀ hs, mul_one, neg_smul]

/-- **The inward wall normals sum to zero**: `e_n + ∑_c (e_{n-1-c} - e_{n-c}) - e₀ = 0`. -/
theorem sum_wallNormal : ∑ i : Fin (n + 2), wallNormal i = 0 := by
  have h := Fin.sum_univ_castSucc_sub_succ fun k : Fin (n + 1) ↦ (Pi.single k 1 : Fin (n + 1) → ℤ)
  have h2 : ∑ c : Fin n, (Pi.single c.rev.castSucc 1 + Pi.single c.rev.succ (-1) :
      Fin (n + 1) → ℤ) = Pi.single 0 1 - Pi.single (Fin.last n) 1 := by
    rw [← h]
    exact Fintype.sum_equiv Fin.revPerm _ _ fun c ↦ by simp [sub_eq_add_neg, Pi.single_neg]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, Fin.succ_last, wallNormal_zero, wallNormal_last]
  simp only [wallNormal_succ_castSucc]
  rw [h2, Pi.single_neg]
  abel

/-- **[Q] (2.11)**: weights proportional to the lengths of the wall normals, `wᵢ = c |nᵢ|`,
balance the bond directions at every site, `∑ᵢ wᵢ dᵢ = -r (∑ᵢ wᵢ n̂ᵢ) = 0`. In three dimensions
`|nᵢ| = (1, √2, √2, 1)` (`wallNormal_dotProduct_self`), and `c = 6` gives [Q]'s standard weights
`(6, 6√2, 6√2, 6)`. -/
theorem sum_smul_bondDirection (c : ℝ) (r : SignedPerm (Fin (n + 1))) :
    ∑ i, (c * √((wallNormal i ⬝ᵥ wallNormal i : ℤ) : ℝ)) • bondDirection r i = 0 := by
  have h : ∀ i : Fin (n + 2), (c * √((wallNormal i ⬝ᵥ wallNormal i : ℤ) : ℝ)) •
      bondDirection r i = -(c • (r • fun μ ↦ (wallNormal i μ : ℝ))) := fun i ↦ by
    have hs := (Real.sqrt_pos.2 (intCast_wallNormal_dotProduct_self_pos i)).ne'
    rw [bondDirection, smul_neg, smul_smul, mul_assoc, mul_inv_cancel₀ hs, mul_one]
  have h0 : ∑ i : Fin (n + 2), (fun μ ↦ (wallNormal i μ : ℝ)) = 0 := by
    ext μ
    have := congrFun (sum_wallNormal (n := n)) μ
    rw [Finset.sum_apply] at this
    simp only [Finset.sum_apply, Pi.zero_apply]
    exact_mod_cast this
  rw [Finset.sum_congr rfl fun i _ ↦ h i, Finset.sum_neg_distrib, ← Finset.smul_sum,
    ← Finset.smul_sum, h0, smul_zero, smul_zero, neg_zero]

variable {s : Type*} [DecidableEq s]

/-- The **hopping block** (2.13) of the bond of type `i` at a site with linear part `r`, for spin
matrices `γ`: `w(x, x^{(i)}) = (w_i / 2) (ρ - γ_d)`, `γ_d = ∑ μ, d μ • γ μ`,
`d = bondDirection r i`. -/
noncomputable def bondHopping (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) : Matrix s s ℂ :=
  ((w i / 2 : ℝ) : ℂ) • ((ρ : ℂ) • 1 - ∑ μ, (bondDirection r i μ : ℂ) • γ μ)

/-- The hopping matrix is linear under a common rescaling of the weights. -/
theorem bondHopping_smul_weights (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ c : ℝ) (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondHopping γ (c • w) ρ r i = (c : ℂ) • bondHopping γ w ρ r i := by
  simp only [bondHopping, Pi.smul_apply, smul_eq_mul, mul_div_assoc,
    Complex.ofReal_mul, mul_smul]

/-- **Balanced weights cancel the Clifford parts at each site**: if `∑ᵢ wᵢ dᵢ = 0` at every
linear part (e.g. the standard weights, `sum_smul_bondDirection`), then
`∑ᵢ w(x, x^{(i)}) = (ρ/2) ∑ᵢ wᵢ`. -/
theorem sum_bondHopping (γ : Fin (n + 1) → Matrix s s ℂ) {w : Fin (n + 2) → ℝ}
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) (ρ : ℝ) (r : SignedPerm (Fin (n + 1))) :
    ∑ i, bondHopping γ w ρ r i = ((ρ / 2 * ∑ i, w i : ℝ) : ℂ) • 1 := by
  have h0 : ∀ μ, ∑ i, ((w i / 2 : ℝ) : ℂ) * (bondDirection r i μ : ℂ) = 0 := fun μ ↦ by
    have := congrFun (hw r) μ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    have h' : ∑ i, w i / 2 * bondDirection r i μ = 0 := by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, this, zero_div]
    exact_mod_cast h'
  simp only [bondHopping, smul_sub, smul_smul, Finset.smul_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h0, zero_smul, Finset.sum_const_zero, sub_zero]
  congr 1
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Transposing a reversed bond replaces each spin matrix by its negative transpose. -/
theorem transpose_bondHopping (γ : Fin (n + 1) → Matrix s s ℂ)
    (w : Fin (n + 2) → ℝ) (ρ : ℝ) (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    (bondHopping γ w ρ (r * (wallReflection i).right) i)ᵀ =
      bondHopping (fun μ ↦ -(γ μ)ᵀ) w ρ r i := by
  simp only [bondHopping, transpose_smul, transpose_sub, transpose_one, transpose_sum,
    bondDirection_mul_wallReflection_right, Pi.neg_apply, Complex.ofReal_neg,
    neg_smul, smul_neg, transpose_neg]

/-- **The reversed hopping block is the adjoint with the opposite spin matrices**: for Hermitian
`γ`, `w(x', x)ᴴ` is the block of `x → x'` for `-γ`. -/
theorem conjTranspose_bondHopping {γ : Fin (n + 1) → Matrix s s ℂ}
    (hγ : ∀ μ, (γ μ).IsHermitian) (w : Fin (n + 2) → ℝ) (ρ : ℝ) (r : SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) :
    (bondHopping γ w ρ (r * (wallReflection i).right) i)ᴴ = bondHopping (-γ) w ρ r i := by
  have hγ' : ∀ μ, (γ μ)ᴴ = γ μ := fun μ ↦ (hγ μ).eq
  simp only [bondHopping, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
    conjTranspose_sum, conjTranspose_neg, hγ', bondDirection_mul_wallReflection_right,
    Pi.neg_apply, Complex.ofReal_neg, neg_smul, smul_neg, Complex.star_def, Complex.conj_ofReal]

/-- Block-diagonal spin matrices give block-diagonal hopping blocks. -/
theorem bondHopping_fromBlocks {t : Type*} [DecidableEq t] (σ : Fin (n + 1) → Matrix s s ℂ)
    (τ : Fin (n + 1) → Matrix t t ℂ) (w : Fin (n + 2) → ℝ) (ρ : ℝ)
    (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondHopping (fun μ ↦ fromBlocks (σ μ) 0 0 (τ μ)) w ρ r i =
      fromBlocks (bondHopping σ w ρ r i) 0 0 (bondHopping τ w ρ r i) := by
  ext (α | α) (β | β) <;> simp [bondHopping, Matrix.sum_apply, Matrix.one_apply]

end Hopping

/-! ### The chamber Dirac matrix -/

section Dirac

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [DecidableEq s]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)

/-- **The chamber Dirac matrix** (2.14) over `X` with spin matrices `γ`, weights `w`, Wilson
parameter `ρ`, mass parameter `M` and `U(1)` link field `u`:
`(𝒟 ψ)(x) = M ψ(x) - ∑ᵢ w(x, x^{(i)}) U(x, x^{(i)}) ψ(x^{(i)})`. -/
noncomputable def chamberDirac :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  (M : ℂ) • 1 - ∑ i, hoppingMatrix (chamberNeighbor p · i) fun x ↦
    (bondPhase p u x i : ℂ) • bondHopping γ w ρ x.2 i

theorem chamberDirac_apply (a b : (X × SignedPerm (Fin (n + 1))) × s) :
    chamberDirac p γ w ρ M u a b = (if a = b then (M : ℂ) else 0) -
      ∑ i, if chamberNeighbor p a.1 i = b.1 then
        (bondPhase p u a.1 i : ℂ) * bondHopping γ w ρ a.1.2 i a.2 b.2 else 0 := by
  simp [chamberDirac, Matrix.one_apply, hoppingMatrix_apply, Matrix.sum_apply]

/-- Rescaling the hopping weights and shifting the mass rescales the chamber matrix and adds
that mass shift to its diagonal. -/
theorem chamberDirac_smul_weights_add_mass (c μ : ℝ) :
    chamberDirac p γ (c • w) ρ (c * M + μ) u =
      (c : ℂ) • chamberDirac p γ w ρ M u + (μ : ℂ) • 1 := by
  have hmat (i : Fin (n + 2)) :
      hoppingMatrix (chamberNeighbor p · i)
        (fun x ↦ (bondPhase p u x i : ℂ) • bondHopping γ (c • w) ρ x.2 i) =
      (c : ℂ) • hoppingMatrix (chamberNeighbor p · i)
        (fun x ↦ (bondPhase p u x i : ℂ) • bondHopping γ w ρ x.2 i) := by
    rw [smul_hoppingMatrix]
    congr 1
    funext x
    rw [bondHopping_smul_weights, smul_comm]
  simp only [chamberDirac, hmat, Complex.ofReal_add, Complex.ofReal_mul, add_smul,
    mul_smul, smul_sub, Finset.smul_sum]
  abel

/-- **Each row of `𝒟` is finite**, over any quotient `X`, also infinite (`X = ℤ^(n+1)`): it is
supported on the site and its neighbours. -/
theorem support_chamberDirac_row_subset (a : (X × SignedPerm (Fin (n + 1))) × s) :
    (support fun b ↦ chamberDirac p γ w ρ M u a b) ⊆
      insert a (Set.range fun q : Fin (n + 2) × s ↦ (chamberNeighbor p a.1 q.1, q.2)) := by
  intro b hb
  rw [Function.mem_support] at hb
  by_contra hbS
  refine hb ?_
  have h1 : a ≠ b := fun h ↦ hbS (h ▸ Set.mem_insert _ _)
  have h2 : ∀ i, chamberNeighbor p a.1 i ≠ b.1 := fun i h ↦
    hbS (Set.mem_insert_of_mem _ ⟨(i, b.2), Prod.ext h rfl⟩)
  rw [chamberDirac_apply, ite_eq_right h1, Finset.sum_eq_zero fun i _ ↦ ite_eq_right (h2 i)]
  simp

/-- **Each column of `𝒟` is finite**: bonds are undirected (`chamberNeighbor_involutive`). -/
theorem support_chamberDirac_column_subset (a' : (X × SignedPerm (Fin (n + 1))) × s) :
    (support fun b ↦ chamberDirac p γ w ρ M u b a') ⊆
      insert a' (Set.range fun q : Fin (n + 2) × s ↦ (chamberNeighbor p a'.1 q.1, q.2)) := by
  intro b hb
  rw [Function.mem_support] at hb
  by_contra hbS
  refine hb ?_
  have h1 : b ≠ a' := fun h ↦ hbS (h ▸ Set.mem_insert _ _)
  have h2 : ∀ i, chamberNeighbor p b.1 i ≠ a'.1 := fun i h ↦
    hbS (Set.mem_insert_of_mem _ ⟨(i, b.2),
      Prod.ext ((chamberNeighbor_involutive p i).eq_iff.1 h).symm rfl⟩)
  rw [chamberDirac_apply, ite_eq_right h1, Finset.sum_eq_zero fun i _ ↦ ite_eq_right (h2 i)]
  simp

theorem finite_support_chamberDirac_row [Finite s] (a : (X × SignedPerm (Fin (n + 1))) × s) :
    (support fun b ↦ chamberDirac p γ w ρ M u a b).Finite :=
  ((Set.finite_range _).insert a).subset (support_chamberDirac_row_subset p γ w ρ M u a)

theorem finite_support_chamberDirac_column [Finite s]
    (a' : (X × SignedPerm (Fin (n + 1))) × s) :
    (support fun b ↦ chamberDirac p γ w ρ M u b a').Finite :=
  ((Set.finite_range _).insert a').subset (support_chamberDirac_column_subset p γ w ρ M u a')

/-- **The row formula** (2.14) over any quotient `X`, also infinite:
`∑_b 𝒟(a, b) F(b) = M F(a) - ∑ᵢ ∑_β U(a, a^{(i)}) w(a, a^{(i)})_{a β} F(a^{(i)}, β)`. -/
theorem finsum_chamberDirac_mul [Fintype s] (F : (X × SignedPerm (Fin (n + 1))) × s → ℂ)
    (a : (X × SignedPerm (Fin (n + 1))) × s) :
    ∑ᶠ b, chamberDirac p γ w ρ M u a b * F b = M * F a -
      ∑ i, ∑ β, (bondPhase p u a.1 i : ℂ) * bondHopping γ w ρ a.1.2 i a.2 β *
        F (chamberNeighbor p a.1 i, β) := by
  classical
  set S : Finset ((X × SignedPerm (Fin (n + 1))) × s) :=
    insert a (Finset.univ.image fun q : Fin (n + 2) × s ↦ (chamberNeighbor p a.1 q.1, q.2))
  have hS : (support fun b ↦ chamberDirac p γ w ρ M u a b * F b) ⊆ S := fun b hb ↦ by
    have := support_chamberDirac_row_subset p γ w ρ M u a
      (Function.support_mul_subset_left _ _ hb)
    simpa [S] using this
  have hfil : ∀ i, S.filter (fun b ↦ chamberNeighbor p a.1 i = b.1) =
      Finset.univ.map ⟨fun β ↦ (chamberNeighbor p a.1 i, β), fun _ _ h ↦ (Prod.ext_iff.1 h).2⟩ := by
    intro i
    ext b
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, hb⟩
      exact ⟨b.2, Prod.ext hb rfl⟩
    · rintro ⟨β, rfl⟩
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, β), Finset.mem_univ _, rfl⟩), rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hS]
  simp only [chamberDirac_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_mul, Finset.sum_ite_eq]
  congr 1
  · exact ite_eq_left (Finset.mem_insert_self _ _)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, hfil, Finset.sum_map]
  rfl

/-- **The column formula**: `∑_b F(b) 𝒟(b, a') = F(a') M -
∑ᵢ ∑_β F(a'^{(i)}, β) U(a'^{(i)}, a') w(a'^{(i)}, a')_{β a'}`. -/
theorem finsum_mul_chamberDirac [Fintype s] (F : (X × SignedPerm (Fin (n + 1))) × s → ℂ)
    (a' : (X × SignedPerm (Fin (n + 1))) × s) :
    ∑ᶠ b, F b * chamberDirac p γ w ρ M u b a' = F a' * M -
      ∑ i, ∑ β, F (chamberNeighbor p a'.1 i, β) *
        ((bondPhase p u (chamberNeighbor p a'.1 i) i : ℂ) *
          bondHopping γ w ρ (chamberNeighbor p a'.1 i).2 i β a'.2) := by
  classical
  set S : Finset ((X × SignedPerm (Fin (n + 1))) × s) :=
    insert a' (Finset.univ.image fun q : Fin (n + 2) × s ↦ (chamberNeighbor p a'.1 q.1, q.2))
  have hS : (support fun b ↦ F b * chamberDirac p γ w ρ M u b a') ⊆ S := fun b hb ↦ by
    have := support_chamberDirac_column_subset p γ w ρ M u a'
      (Function.support_mul_subset_right _ _ hb)
    simpa [S] using this
  have hfil : ∀ i, S.filter (fun b ↦ chamberNeighbor p b.1 i = a'.1) =
      Finset.univ.map ⟨fun β ↦ (chamberNeighbor p a'.1 i, β),
        fun _ _ h ↦ (Prod.ext_iff.1 h).2⟩ := by
    intro i
    ext b
    simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_univ, true_and,
      (chamberNeighbor_involutive p i).eq_iff]
    constructor
    · rintro ⟨-, hb⟩
      exact ⟨b.2, Prod.ext hb.symm rfl⟩
    · rintro ⟨β, rfl⟩
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(i, β), Finset.mem_univ _, rfl⟩), rfl⟩
  rw [finsum_eq_sum_of_support_subset _ hS]
  simp only [chamberDirac_apply, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.mul_sum, Finset.sum_ite_eq']
  congr 1
  · exact ite_eq_left (Finset.mem_insert_self _ _)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_filter, hfil, Finset.sum_map]
  rfl

variable {γ} in
/-- **The adjoint of the chamber Dirac matrix** (Hermitian `γ`, real `M`) is the chamber Dirac
matrix with spin matrices `-γ`: the scalar hopping part is self-adjoint and the spin hopping part
skew-adjoint ([Q] Prop 2.2, [M] Lemma 2.10). -/
theorem conjTranspose_chamberDirac (hγ : ∀ μ, (γ μ).IsHermitian) :
    (chamberDirac p γ w ρ M u)ᴴ = chamberDirac p (-γ) w ρ M u := by
  simp only [chamberDirac, conjTranspose_sub, conjTranspose_smul, conjTranspose_one,
    conjTranspose_sum, conjTranspose_hoppingMatrix (chamberNeighbor_involutive p _),
    bondPhase_chamberNeighbor, chamberNeighbor_snd, conjTranspose_bondHopping hγ,
    Circle.coe_inv_eq_conj, Complex.star_def, Complex.conj_conj, Complex.conj_ofReal]

/-- Block-diagonal spin matrices give a block-diagonal chamber Dirac matrix. -/
theorem reindex_chamberDirac_fromBlocks {t : Type*} [DecidableEq t]
    (σ : Fin (n + 1) → Matrix s s ℂ) (τ : Fin (n + 1) → Matrix t t ℂ) :
    reindex (prodSumDistrib _ s t) (prodSumDistrib _ s t)
        (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (τ μ)) w ρ M u) =
      fromBlocks (chamberDirac p σ w ρ M u) 0 0 (chamberDirac p τ w ρ M u) := by
  ext (⟨x, α⟩ | ⟨x, α⟩) (⟨y, β⟩ | ⟨y, β⟩) <;>
    simp [chamberDirac_apply, bondHopping_fromBlocks]

/-- **[Q] (2.15), the lattice mass**: for balanced weights (`∑ᵢ wᵢ dᵢ = 0` at every linear part,
e.g. the standard weights) the chamber Dirac matrix is the lattice mass `m = M - (ρ/2) ∑ᵢ wᵢ`
plus the chamber differences:
`(𝒟 ψ)(x) = m ψ(x) + ∑ᵢ w(x, x^{(i)}) (ψ(x) - U(x, x^{(i)}) ψ(x^{(i)}))`. -/
theorem chamberDirac_eq_smul_one_add_sum {w : Fin (n + 2) → ℝ}
    (hw : ∀ r, ∑ i, w i • bondDirection r i = 0) :
    chamberDirac p γ w ρ M u = ((M - ρ / 2 * ∑ i, w i : ℝ) : ℂ) • 1 +
      ∑ i, (hoppingMatrix id (fun x ↦ bondHopping γ w ρ x.2 i) -
        hoppingMatrix (chamberNeighbor p · i) fun x ↦
          (bondPhase p u x i : ℂ) • bondHopping γ w ρ x.2 i) := by
  rw [Finset.sum_sub_distrib, sum_hoppingMatrix]
  simp only [sum_bondHopping γ hw ρ]
  rw [← smul_hoppingMatrix, hoppingMatrix_id_one, chamberDirac, ← add_sub_assoc, ← add_smul]
  congr 2
  push_cast
  ring

variable {σ : Fin (n + 1) → Matrix s s ℂ}

/-- **(2.18)**: for `γ_μ = diag(σ_μ, -σ_μ)` on `s ⊕ s` with Hermitian `σ_μ`, the chamber Dirac
matrix is `diag(𝒟̄, 𝒟̄ᴴ)`, `𝒟̄` the chamber Dirac matrix with spin matrices `σ`. -/
theorem reindex_chamberDirac_fromBlocks_neg (hσ : ∀ μ, (σ μ).IsHermitian) :
    reindex (prodSumDistrib _ s s) (prodSumDistrib _ s s)
        (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M u) =
      fromBlocks (chamberDirac p σ w ρ M u) 0 0 (chamberDirac p σ w ρ M u)ᴴ := by
  rw [reindex_chamberDirac_fromBlocks, conjTranspose_chamberDirac p w ρ M u hσ]
  rfl

variable [Fintype X] [Fintype s]

/-- **[Q] (2.18)**: `det 𝒟 = |det 𝒟̄|²`, as `det 𝒟 = (det 𝒟̄)⋆ det 𝒟̄`. -/
theorem det_chamberDirac_fromBlocks_neg (hσ : ∀ μ, (σ μ).IsHermitian) :
    det (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M u) =
      star (det (chamberDirac p σ w ρ M u)) * det (chamberDirac p σ w ρ M u) := by
  rw [← det_reindex_self (prodSumDistrib (X × SignedPerm (Fin (n + 1))) s s),
    reindex_chamberDirac_fromBlocks_neg p w ρ M u hσ, det_fromBlocks_zero₂₁, det_conjTranspose,
    mul_comm]

theorem det_chamberDirac_fromBlocks_neg_eq_normSq (hσ : ∀ μ, (σ μ).IsHermitian) :
    det (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M u) =
      (Complex.normSq (det (chamberDirac p σ w ρ M u)) : ℂ) := by
  rw [det_chamberDirac_fromBlocks_neg p w ρ M u hσ, Complex.normSq_eq_conj_mul_self]
  rfl

/-- **The chamber determinant is nonnegative** ([Q] Proposition 2.2, [M] Lemma 2.10): for every
`U(1)` link field, real weights, Wilson parameter and mass, `det 𝒟 ≥ 0` in `ℂ` (real and
nonnegative). -/
theorem det_chamberDirac_fromBlocks_neg_nonneg (hσ : ∀ μ, (σ μ).IsHermitian) :
    0 ≤ det (chamberDirac p (fun μ ↦ fromBlocks (σ μ) 0 0 (-σ μ)) w ρ M u) := by
  rw [det_chamberDirac_fromBlocks_neg p w ρ M u hσ]
  exact star_mul_self_nonneg _

end Dirac

/-- **[Q] Proposition 2.2 in three dimensions**: with the Pauli matrices and
`γ_μ = diag(σ_μ, -σ_μ)` on `ℂ⁴ = ℂ² ⊕ ℂ²` ((2.12)), the chamber determinant
`det 𝒟 = |det 𝒟̄|²` is nonnegative for every `U(1)` link field on every quotient of `ℤ³`, all
real weights, Wilson parameter and mass. -/
theorem det_chamberDirac_pauli_nonneg {X : Type*} [AddCommGroup X] [DecidableEq X] [Fintype X]
    (p : (Fin 3 → ℤ) →+ X) (w : Fin 4 → ℝ) (ρ M : ℝ) (u : CubicalCell X (Fin 3) 1 → Circle) :
    0 ≤ det (chamberDirac p (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M u) :=
  det_chamberDirac_fromBlocks_neg_nonneg p w ρ M u isHermitian_pauli

/-! ### Gauge and translation covariance -/

section Covariance

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [DecidableEq s]
  (p : (Fin (n + 1) → ℤ) →+ X) (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
  (ρ M : ℝ)

/-- **Gauge covariance**: if the bond phases of `u'` are those of `u` conjugated by
`c : X → U(1)` at the photon sites of the two ends, the chamber Dirac matrices are conjugate by
the site-diagonal unitary `c ∘ π`. -/
theorem chamberDirac_eq_diagonal_mul_mul_diagonal [Fintype X] [Fintype s]
    {u u' : CubicalCell X (Fin (n + 1)) 1 → Circle} (c : X → Circle)
    (h : ∀ x i, bondPhase p u' x i = (c x.1)⁻¹ * bondPhase p u x i * c (chamberNeighbor p x i).1) :
    chamberDirac p γ w ρ M u' = diagonal (fun a ↦ (((c a.1.1)⁻¹ : Circle) : ℂ)) *
      chamberDirac p γ w ρ M u * diagonal (fun a ↦ (c a.1.1 : ℂ)) := by
  ext a b
  rw [mul_diagonal, diagonal_mul, chamberDirac_apply, chamberDirac_apply, mul_sub, sub_mul,
    Finset.mul_sum, Finset.sum_mul]
  congr 1
  · split_ifs with hab
    · rw [hab, mul_comm, ← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
    · rw [mul_zero, zero_mul]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs with hN
    · rw [h, ← hN, Circle.coe_mul, Circle.coe_mul]
      ring
    · rw [mul_zero, zero_mul]

theorem det_chamberDirac_of_bondPhase_eq [Fintype X] [Fintype s]
    {u u' : CubicalCell X (Fin (n + 1)) 1 → Circle} (c : X → Circle)
    (h : ∀ x i, bondPhase p u' x i = (c x.1)⁻¹ * bondPhase p u x i * c (chamberNeighbor p x i).1) :
    det (chamberDirac p γ w ρ M u') = det (chamberDirac p γ w ρ M u) := by
  have h1 : (fun a : (X × SignedPerm (Fin (n + 1))) × s ↦
      (((c a.1.1)⁻¹ : Circle) : ℂ) * (c a.1.1 : ℂ)) = fun _ ↦ 1 := by
    funext a
    rw [← Circle.coe_mul, inv_mul_cancel, Circle.coe_one]
  rw [chamberDirac_eq_diagonal_mul_mul_diagonal p γ w ρ M c h, det_mul, det_mul, mul_right_comm,
    ← det_mul, diagonal_mul_diagonal, h1, diagonal_one, det_one, one_mul]

omit [DecidableEq X] in
/-- **Gauge covariance of the bond phases** of a real gauge field ([Q] §2.4):
`U_{A + dχ}(x, x') = e^{-iqχ(π x)} U_A(x, x') e^{iqχ(π x')}`, `U_A = e^{iqA}`. -/
theorem bondPhase_exp_add_coboundary (q : ℝ) (A : CubicalCell X (Fin (n + 1)) 1 → ℝ)
    (χ : CubicalCell X (Fin (n + 1)) 0 → ℝ) (x : X × SignedPerm (Fin (n + 1)))
    (i : Fin (n + 2)) :
    bondPhase p (fun b ↦ Circle.exp
        (q * (A + CubicalCochain.coboundary (fun μ ↦ p (Pi.single μ 1)) 0 χ) b)) x i =
      (Circle.exp (q * χ (vertexEquiv x.1)))⁻¹ * bondPhase p (fun b ↦ Circle.exp (q * A b)) x i *
        Circle.exp (q * χ (vertexEquiv (chamberNeighbor p x i).1)) := by
  by_cases hi : i = Fin.last (n + 1)
  · subst hi
    rw [chamberNeighbor_last_fst]
    simp only [bondPhase, ite_true]
    rcases Int.units_eq_one_or (x.2.left (x.2.right 0)) with hs | hs <;> rw [hs]
    · simp only [ite_true, Pi.add_apply, CubicalCochain.coboundary_zero_apply, Units.val_one,
        one_smul]
      rw [← Circle.exp_neg, ← Circle.exp_add, ← Circle.exp_add]
      congr 1
      ring
    · simp only [show (-1 : ℤˣ) ≠ 1 by decide, ite_false, Pi.add_apply,
        CubicalCochain.coboundary_zero_apply, sub_add_cancel, Units.val_neg, Units.val_one,
        neg_smul, one_smul, ← sub_eq_add_neg]
      simp only [← Circle.exp_neg, ← Circle.exp_add]
      congr 1
      ring
  · simp only [bondPhase, hi, ite_false, chamberNeighbor_fst_of_ne p x hi, mul_one,
      inv_mul_cancel]

/-- **The chamber determinant is gauge invariant**: `det 𝒟_{A + dχ} = det 𝒟_A`. -/
theorem det_chamberDirac_exp_add_coboundary [Fintype X] [Fintype s] (q : ℝ)
    (A : CubicalCell X (Fin (n + 1)) 1 → ℝ) (χ : CubicalCell X (Fin (n + 1)) 0 → ℝ) :
    det (chamberDirac p γ w ρ M fun b ↦ Circle.exp
        (q * (A + CubicalCochain.coboundary (fun μ ↦ p (Pi.single μ 1)) 0 χ) b)) =
      det (chamberDirac p γ w ρ M fun b ↦ Circle.exp (q * A b)) :=
  det_chamberDirac_of_bondPhase_eq p γ w ρ M (fun k ↦ Circle.exp (q * χ (vertexEquiv k)))
    (bondPhase_exp_add_coboundary p q A χ)

/-- **Translation covariance**: translating the link field by `a` translates the chamber Dirac
matrix, `𝒟_{τ_a^* u} = 𝒟_u ∘ (τ_a × τ_a)`. -/
theorem chamberDirac_translate (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (a : X) :
    chamberDirac p γ w ρ M (fun c ↦ u ⟨c.site + a, c.dirs⟩) =
      (chamberDirac p γ w ρ M u).submatrix
        (prodCongr (prodCongr (Equiv.addRight a) (.refl _)) (.refl s))
        (prodCongr (prodCongr (Equiv.addRight a) (.refl _)) (.refl s)) := by
  ext ⟨⟨k, r⟩, α⟩ ⟨⟨k', r'⟩, β⟩
  simp only [submatrix_apply, prodCongr_apply, coe_addRight, coe_refl, Prod.map_apply, id_eq,
    chamberDirac_apply, bondPhase_translate]
  congr 1
  · simp only [Prod.mk.injEq, add_left_inj]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h := chamberNeighbor_add_fst p (k, r) a i
    simp only at h
    rw [h]
    simp only [Prod.ext_iff, add_left_inj]

theorem det_chamberDirac_translate [Fintype X] [Fintype s]
    (u : CubicalCell X (Fin (n + 1)) 1 → Circle) (a : X) :
    det (chamberDirac p γ w ρ M fun c ↦ u ⟨c.site + a, c.dirs⟩) =
      det (chamberDirac p γ w ρ M u) := by
  rw [chamberDirac_translate, det_submatrix_equiv_self]

end Covariance

/-! ### The real part and the lattice mass -/

section RealPart

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [DecidableEq s]
  (p : (Fin (n + 1) → ℤ) →+ X) (u : CubicalCell X (Fin (n + 1)) 1 → Circle)

/-- The **parallel transport along the bonds of type `i`**,
`(Tᵢ ψ)(x) = U(x, x^{(i)}) ψ(x^{(i)})`: a self-adjoint unitary (`conjTranspose_bondTransport`,
`bondTransport_mul_self`; [M] Lemma 2.10). -/
noncomputable def bondTransport (i : Fin (n + 2)) :
    Matrix ((X × SignedPerm (Fin (n + 1))) × s) ((X × SignedPerm (Fin (n + 1))) × s) ℂ :=
  hoppingMatrix (chamberNeighbor p · i) fun x ↦ (bondPhase p u x i : ℂ) • 1

theorem conjTranspose_bondTransport (i : Fin (n + 2)) :
    (bondTransport (s := s) p u i)ᴴ = bondTransport p u i := by
  simp only [bondTransport, conjTranspose_hoppingMatrix (chamberNeighbor_involutive p i),
    conjTranspose_smul, conjTranspose_one, bondPhase_chamberNeighbor, Circle.coe_inv_eq_conj,
    Complex.star_def, Complex.conj_conj]

theorem bondTransport_mul_self [Fintype X] [Fintype s] (i : Fin (n + 2)) :
    bondTransport (s := s) p u i * bondTransport p u i = 1 := by
  have hN : (chamberNeighbor p · i) ∘ (chamberNeighbor p · i) = id :=
    funext fun x ↦ chamberNeighbor_chamberNeighbor p x i
  have hB : (fun x ↦ ((bondPhase p u x i : ℂ) • (1 : Matrix s s ℂ)) *
      ((bondPhase p u (chamberNeighbor p x i) i : ℂ) • 1)) = fun _ ↦ 1 := by
    funext x
    rw [smul_mul_smul_comm, one_mul, bondPhase_chamberNeighbor, ← Circle.coe_mul,
      mul_inv_cancel, Circle.coe_one, one_smul]
  rw [bondTransport, hoppingMatrix_mul_hoppingMatrix, hN, hB, hoppingMatrix_id_one]

/-- The two spin signs of a hopping block sum to its scalar part: `w(γ) + w(-γ) = ρ wᵢ`. -/
theorem bondHopping_add_bondHopping_neg (γ : Fin (n + 1) → Matrix s s ℂ) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    bondHopping γ w ρ r i + bondHopping (-γ) w ρ r i = ((ρ * w i : ℝ) : ℂ) • 1 := by
  simp only [bondHopping, Pi.neg_apply, smul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
  push_cast
  module

variable {γ : Fin (n + 1) → Matrix s s ℂ} (w : Fin (n + 2) → ℝ) (ρ M : ℝ)

/-- **The Hermitian part of the chamber Dirac matrix** ([Q] Proposition 2.2): for Hermitian `γ`,
`𝒟 + 𝒟ᴴ = 2M - ρ ∑ᵢ wᵢ Tᵢ`; the spin hopping is skew-adjoint and drops out. -/
theorem chamberDirac_add_conjTranspose (hγ : ∀ μ, (γ μ).IsHermitian) :
    chamberDirac p γ w ρ M u + (chamberDirac p γ w ρ M u)ᴴ =
      ((2 * M : ℝ) : ℂ) • 1 - ∑ i, ((ρ * w i : ℝ) : ℂ) • bondTransport p u i := by
  rw [conjTranspose_chamberDirac p w ρ M u hγ, chamberDirac, chamberDirac, sub_add_sub_comm,
    ← add_smul, ← Finset.sum_add_distrib, Complex.ofReal_mul, Complex.ofReal_ofNat, two_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hoppingMatrix_add, bondTransport, smul_hoppingMatrix]
  congr 1
  funext x
  rw [← smul_add, bondHopping_add_bondHopping_neg, smul_comm]

/-- **[Q] Proposition 2.2, the real part**: `Re 𝒟 = m + (ρ/2) ∇ᴴ ∇` with the lattice mass
`m = M - (ρ/2) ∑ᵢ wᵢ` (2.15) and `∇ᴴ ∇ = ∑ᵢ (wᵢ/2) (1 - Tᵢ)ᴴ (1 - Tᵢ)`, the gradient
`(∇ ψ)(x, i) = √(wᵢ/2) (ψ(x) - U(x, x^{(i)}) ψ(x^{(i)}))`, written here as
`𝒟 + 𝒟ᴴ = 2m + ρ ∇ᴴ ∇`. -/
theorem chamberDirac_add_conjTranspose_eq [Fintype X] [Fintype s]
    (hγ : ∀ μ, (γ μ).IsHermitian) :
    chamberDirac p γ w ρ M u + (chamberDirac p γ w ρ M u)ᴴ =
      ((2 * (M - ρ / 2 * ∑ i, w i) : ℝ) : ℂ) • 1 +
        ∑ i, ((ρ * w i / 2 : ℝ) : ℂ) •
          ((1 - bondTransport p u i)ᴴ * (1 - bondTransport p u i)) := by
  have h2 : ∀ i, (1 - bondTransport (s := s) p u i)ᴴ * (1 - bondTransport p u i) =
      (2 : ℂ) • (1 - bondTransport p u i) := fun i ↦ by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_bondTransport, sub_mul, mul_sub,
      mul_sub, one_mul, mul_one, one_mul, bondTransport_mul_self, two_smul]
    abel
  simp only [h2, smul_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul,
    chamberDirac_add_conjTranspose p u w ρ M hγ]
  have hc : ∀ i, ((ρ * w i / 2 : ℝ) : ℂ) * 2 = ((ρ * w i : ℝ) : ℂ) := fun i ↦ by
    push_cast
    ring
  simp only [hc, ← add_sub_assoc, ← add_smul]
  congr 2
  push_cast
  rw [← Finset.mul_sum]
  ring

/-- **[M] Lemma 2.10**: for `ρ ≥ 0` and `wᵢ ≥ 0` the Hermitian part of the chamber Dirac matrix is
bounded below by the lattice mass: `𝒟 + 𝒟ᴴ - 2m` is positive semidefinite. -/
theorem posSemidef_chamberDirac_add_conjTranspose_sub [Finite X] [Finite s]
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i) :
    (chamberDirac p γ w ρ M u + (chamberDirac p γ w ρ M u)ᴴ -
      ((2 * (M - ρ / 2 * ∑ i, w i) : ℝ) : ℂ) • 1).PosSemidef := by
  have := Fintype.ofFinite X
  have := Fintype.ofFinite s
  rw [chamberDirac_add_conjTranspose_eq p u w ρ M hγ, add_sub_cancel_left]
  refine posSemidef_sum _ fun i _ ↦ (posSemidef_conjTranspose_mul_self _).smul ?_
  exact Complex.zero_le_real.2 (by have := hw i; positivity)

/-- **[M] Lemma 2.10**: `Re ⟨v, 𝒟 v⟩ ≥ m ‖v‖²`, `m = M - (ρ/2) ∑ᵢ wᵢ`, for `ρ ≥ 0`, `wᵢ ≥ 0`. -/
theorem mul_re_dotProduct_le_re_dotProduct_chamberDirac_mulVec [Fintype X] [Fintype s]
    (hγ : ∀ μ, (γ μ).IsHermitian) (hρ : 0 ≤ ρ) (hw : ∀ i, 0 ≤ w i)
    (v : (X × SignedPerm (Fin (n + 1))) × s → ℂ) :
    (M - ρ / 2 * ∑ i, w i) * (star v ⬝ᵥ v).re ≤
      (star v ⬝ᵥ (chamberDirac p γ w ρ M u *ᵥ v)).re := by
  have h := PosSemidef.dotProduct_mulVec_nonneg
    (posSemidef_chamberDirac_add_conjTranspose_sub p u w ρ M hγ hρ hw) v
  have hstar : star v ⬝ᵥ ((chamberDirac p γ w ρ M u)ᴴ *ᵥ v) =
      star (star v ⬝ᵥ (chamberDirac p γ w ρ M u *ᵥ v)) := by
    rw [dotProduct_mulVec, ← star_mulVec, star_dotProduct]
  rw [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, hstar, smul_mulVec, one_mulVec,
    dotProduct_smul, smul_eq_mul] at h
  have h' := (Complex.nonneg_iff.1 h).1
  simp only [Complex.sub_re, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h'
  linarith

end RealPart

/-! ### The norm bound -/

section Norm

open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {X : Type*} [AddCommGroup X] [DecidableEq X] {s : Type*} [DecidableEq s]
  [Fintype s] {γ : Fin (n + 1) → Matrix s s ℂ}

/-- **The norm of a hopping block** for a Hermitian Clifford family `γ`:
`‖(wᵢ/2)(ρ - γ_d)‖ ≤ (|wᵢ|/2)(|ρ| + 1)`, since `γ_d` is a self-adjoint involution for the unit
vector `d`. -/
theorem l2_opNorm_bondHopping_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) (w : Fin (n + 2) → ℝ)
    (ρ : ℝ) (r : SignedPerm (Fin (n + 1))) (i : Fin (n + 2)) :
    ‖bondHopping γ w ρ r i‖ ≤ |w i| / 2 * (|ρ| + 1) := by
  have hγ' : ∀ μ, (γ μ)ᴴ = γ μ := fun μ ↦ (hγ μ).eq
  have hGH : (∑ μ, (bondDirection r i μ : ℂ) • γ μ)ᴴ = ∑ μ, (bondDirection r i μ : ℂ) • γ μ := by
    simp only [conjTranspose_sum, conjTranspose_smul, hγ', Complex.star_def, Complex.conj_ofReal]
  have hGG : (∑ μ, (bondDirection r i μ : ℂ) • γ μ) * (∑ μ, (bondDirection r i μ : ℂ) • γ μ) =
      1 := by
    rw [sum_smul_mul_sum_smul_of_anticomm hγγ]
    have h := bondDirection_dotProduct_self r i
    have h' : ∑ μ, (bondDirection r i μ : ℂ) * (bondDirection r i μ : ℂ) = 1 := by
      exact_mod_cast h
    rw [h', one_smul]
  have hGn : ‖∑ μ, (bondDirection r i μ : ℂ) • γ μ‖ ≤ 1 := by
    have h := l2_opNorm_conjTranspose_mul_self (∑ μ, (bondDirection r i μ : ℂ) • γ μ)
    rw [hGH, hGG] at h
    nlinarith [norm_nonneg (∑ μ, (bondDirection r i μ : ℂ) • γ μ), l2_opNorm_one_le (n := s)
      (𝕜 := ℂ)]
  rw [bondHopping, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
  gcongr
  calc _ ≤ ‖(ρ : ℂ) • (1 : Matrix s s ℂ)‖ + ‖∑ μ, (bondDirection r i μ : ℂ) • γ μ‖ :=
        norm_sub_le _ _
    _ ≤ |ρ| * 1 + 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        gcongr
        exact l2_opNorm_one_le
    _ = |ρ| + 1 := by rw [mul_one]

variable [Fintype X] (p : (Fin (n + 1) → ℤ) →+ X) (w : Fin (n + 2) → ℝ) (ρ M : ℝ)
  (u : CubicalCell X (Fin (n + 1)) 1 → Circle)

/-- **The norm bound of [Q] Proposition 2.2**: for a Hermitian Clifford family `γ`,
`‖𝒟‖ ≤ |M| + ((1 + |ρ|)/2) ∑ᵢ |wᵢ|` in the `L²` operator norm: each bond type contributes a
unitary relabelling with phases times a block of norm at most `(|wᵢ|/2)(1 + |ρ|)`. -/
theorem l2_opNorm_chamberDirac_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) :
    ‖chamberDirac p γ w ρ M u‖ ≤ |M| + (1 + |ρ|) / 2 * ∑ i, |w i| := by
  rw [chamberDirac]
  refine (norm_sub_le _ _).trans ?_
  gcongr ?_ + ?_
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg M) l2_opNorm_one_le
  · refine (norm_sum_le _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine l2_opNorm_hoppingMatrix_le (chamberNeighbor_involutive p i).bijective _
      (by positivity) fun x ↦ ?_
    rw [norm_smul, Circle.norm_coe, one_mul]
    refine (l2_opNorm_bondHopping_le hγ hγγ w ρ x.2 i).trans (le_of_eq ?_)
    ring

/-- **The determinant bound of [Q] (2.22)**:
`‖det 𝒟‖ ≤ ‖𝒟‖ ^ N ≤ (|M| + ((1 + |ρ|)/2) ∑ᵢ |wᵢ|) ^ N`, `N` the number of spinor components. -/
theorem norm_det_chamberDirac_le (hγ : ∀ μ, (γ μ).IsHermitian)
    (hγγ : ∀ μ ν, γ μ * γ ν + γ ν * γ μ = if μ = ν then 2 else 0) :
    ‖det (chamberDirac p γ w ρ M u)‖ ≤ (|M| + (1 + |ρ|) / 2 * ∑ i, |w i|) ^
      Fintype.card ((X × SignedPerm (Fin (n + 1))) × s) :=
  (norm_det_le_l2_opNorm_pow _).trans
    (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_chamberDirac_le p w ρ M u hγ hγγ) _)

end Norm

open scoped Matrix.Norms.L2Operator in
/-- **[Q] Proposition 2.2, the norm bound in three dimensions**: with the Pauli matrices and
`γ_μ = diag(σ_μ, -σ_μ)`, `‖𝒟‖ ≤ |M| + ((1 + |ρ|)/2) ∑ᵢ |wᵢ|` (for `wᵢ > 0`, `0 < ρ < 1` this
is [Q]'s `|M| + ((1 + ρ)/2) ∑ᵢ wᵢ`). -/
theorem l2_opNorm_chamberDirac_pauli_le {X : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype X] (p : (Fin 3 → ℤ) →+ X) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (u : CubicalCell X (Fin 3) 1 → Circle) :
    ‖chamberDirac p (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M u‖ ≤
      |M| + (1 + |ρ|) / 2 * ∑ i, |w i| :=
  l2_opNorm_chamberDirac_le p w ρ M u
    (fun μ ↦ (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg)
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)

/-- **[Q] (2.22), the determinant factor in three dimensions**: with the Pauli matrices,
`|det 𝒟| ≤ (|M| + ((1 + |ρ|)/2) ∑ᵢ |wᵢ|) ^ (192 V)`, `V = |X|` the number of photon sites
(`48` chambers per photon site, `4` spinor components). -/
theorem norm_det_chamberDirac_pauli_le {X : Type*} [AddCommGroup X] [DecidableEq X]
    [Fintype X] (p : (Fin 3 → ℤ) →+ X) (w : Fin 4 → ℝ) (ρ M : ℝ)
    (u : CubicalCell X (Fin 3) 1 → Circle) :
    ‖det (chamberDirac p (fun μ ↦ fromBlocks (pauli μ) 0 0 (-pauli μ)) w ρ M u)‖ ≤
      (|M| + (1 + |ρ|) / 2 * ∑ i, |w i|) ^ (192 * Fintype.card X) := by
  have hcard : Fintype.card ((X × SignedPerm (Fin 3)) × (Fin 2 ⊕ Fin 2)) =
      192 * Fintype.card X := by
    have h48 := SignedPerm.card (ι := Fin 3)
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin] at h48
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, h48]
    norm_num
    ring
  rw [← hcard]
  exact norm_det_chamberDirac_le p w ρ M u
    (fun μ ↦ (isHermitian_pauli μ).fromBlocks (by simp) (isHermitian_pauli μ).neg)
    (fromBlocks_neg_anticomm pauli_mul_add_pauli_mul)

end AffineSignedPerm
