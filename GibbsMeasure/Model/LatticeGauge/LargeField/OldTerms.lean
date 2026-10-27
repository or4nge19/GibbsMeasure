/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainStep
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Animal

/-!
# The stored old terms of the effective action: domains, levels, read sets, readers

The objects through which the large-field operation reads the terms of the effective action
created at earlier steps (research note RS11 `old_terms.md` §§2, 5, the leaf `L-old`), on the
carrier's terms `EffectiveActionData.term` evaluated at the real pair `(U, J(U))`.

**Stored terms** (`StoredTerm`): the level `j` of the step that created a term and its
localization domain `X`, a set of cubes of side `M L^j`. Its sites (`StoredTerm.sites`), its
label length `d_j(X)` (`StoredTerm.length`, the carrier's `linearSize`), its analytic domain
`𝒰_j(X)` (`StoredTerm.analyticDomain`) and its read set (`StoredTerm.readLinks`: the links meeting
the sites and the staples through them, the stencil of `J(U)`) are functions of these data. A
local term reads only its read set (`StoredTerm.value_congr`, from `term_realPair_congr`).

**The boundary terms and `V(X⁻)`** (T. Bałaban, CMP 119 (1988) 243, (2.40)–(2.42), pp. 261–262:
`𝐁_k = ∑_j 𝐁^{(j)}`, `𝐁^{(j)} = ∑ 𝐁^{(j)}(X)` over `X ∈ 𝒟_j` with `X ∩ Ω_j ≠ ∅` and
`X ∩ Z_j ≠ ∅`, each term depending on the fields restricted to `X`; CMP 122 (1989) 355, p. 379,
(1.71): `V(X⁻)` is "a sum of a big number of terms, mainly boundary terms from all the
renormalization steps, … localized in `X⁻`"). `IsBoundaryDomain` is the index condition of
(2.41), `storedAction` the sum of the stored terms of levels `1, …, k` localized in a region
`X⁻`, and `storedAction_congr` its locality: it reads the field only on the links meeting `X⁻`
and the staples through them.

**The preparation constituents** (CMP 122 (1989) 175, (1.61)–(1.63), pp. 189–190):
`𝔹_k^{(n)} = ∑_{i ≤ n} ℂ_k^{(i)}` (`preparationBoundary`, `preparationBoundary_succ`), and the
localization domains of `ℂ_k^{(n+1)}`: `X ∈ 𝒟_m`, `X ⊆ Ωᶜ_{m+1}`, `X ∩ Ω_m ≠ ∅`, `X` meeting the
collar `Z_{j+1} ∖ Z″_{j+1}` (`IsPreparationDomain`). For a decreasing sequence the level `m` of
such a domain is determined by its sites (`IsPreparationDomain.level_eq`), as Bałaban's "for a
given `X` there is a minimal index `m`" requires.

**The fluctuation-site readers** (T. Bałaban, CMP 116 (1988) 1, Lemmas 1–2, (1.33), (1.41): the
fluctuation field action is `∑_{Y ∈ 𝒟_k} 𝐕_k(Y)`, each term depending on the fields restricted to
the interior of `Y`). The readers of a cube are the localization domains containing it
(`IsCubeReader`); there are at most `(2 d)^{2 (n - 1)}` of `n` cubes
(`ncard_isCubeReader_le`, by the lattice-animal bound `SimpleGraph.card_animals_le`): the
complete-atom count of the old-term resummation.

What is **not** here: the pieces of the re-expansions of the old terms around a new background
(RS11 (2.1)), their bounds (2.2), the chart loss and the pocket life. They read the background
fields `U_k(·)` of CMP 102b Theorem 1 and the random-walk expansions of CMP 116 §1.
-/

@[expose] public section

open Finset

namespace LatticeGauge.LargeField

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder ι]

/-! ### Stored terms -/

section Stored

variable {t M L : ℕ}

variable (t M L) in
/-- **A stored term** of the effective action: the level `j` of the step that created it and its
localization domain, a set of cubes of side `M L^j` (CMP 119 (1988) 243, (2.41)). -/
structure StoredTerm where
  /-- The level `j` of the step that created the term. -/
  level : ℕ
  /-- The localization domain `X`, a set of cubes of side `M L^j`. -/
  domain : Finset (ι → ZMod (cubeCount t M L level))

namespace StoredTerm

variable (T : StoredTerm (ι := ι) t M L)

/-- The sites of the localization domain. -/
def sites : Set (ι → ZMod t) :=
  domainSites t M L T.level T.domain

/-- **The label length** `d_j(X)` of the term (CMP 109, p. 257), in cubes of its level. -/
noncomputable def length : ℝ :=
  linearSize _ T.domain

/-- **The read set**: the links meeting the sites of the domain and the staples through them,
the stencil of the pair `(U, J(U))` at which the term is evaluated. -/
def readLinks : Set (LatticeLink (ι → ZMod t) ι) :=
  {m | ∃ l : LatticeLink (ι → ZMod t) ι, l.Meets (Pi.single · 1) T.sites ∧
    (m = l ∨ m ∈ stapleLinks l)}

/-- **The analytic domain** `𝒰_j(X)` of the term, for a choice of domains of the levels. -/
def analyticDomain {A : Type*} [CStarAlgebra A]
    (𝒰 : (j : ℕ) → Finset (ι → ZMod (cubeCount t M L j)) → Set (ConfigPair (ι → ZMod t) ι A)) :
    Set (ConfigPair (ι → ZMod t) ι A) :=
  𝒰 T.level T.domain

variable {A : Type*} [CStarAlgebra A] [NeZero t] (proj : A →L[ℂ] A)

/-- **The value of a stored term** at a real configuration: the term of its level and domain,
at the coupling `g_{j-1}` of the step creating it, at the pair `(U, J_j(U))`. -/
noncomputable def value (B : EffectiveActionData ι A t M L)
    (U : LatticeLink (ι → ZMod t) ι → unitary A) : ℂ :=
  B.term T.level T.domain (B.coupling (T.level - 1)) (realPair t L proj T.level U)

omit [LinearOrder ι] [NeZero t] in
/-- **A local stored term reads only its read set** (CMP 119 (2.42) (i): "it depends on `U_k`
restricted to `X`"). -/
theorem value_congr {B : EffectiveActionData ι A t M L} (hB : B.IsLocalAt T.level)
    {U U' : LatticeLink (ι → ZMod t) ι → unitary A} (h : ∀ m ∈ T.readLinks, U m = U' m) :
    T.value proj B U = T.value proj B U' :=
  term_realPair_congr proj hB _ _ fun l hl ↦
    ⟨h l ⟨l, hl, Or.inl rfl⟩, fun m hm ↦ h m ⟨l, hl, Or.inr hm⟩⟩

end StoredTerm

/-! ### The boundary terms and `V(X⁻)` -/

/-- **The index condition of the boundary terms** (CMP 119 (2.41)): a localization domain meeting
the domain `Ω_j` and the large-field region `Z_j` of its level. -/
def IsBoundaryDomain (Ω Z : ℕ → Set (ι → ZMod t)) (T : StoredTerm (ι := ι) t M L) : Prop :=
  IsLocalizationDomain _ T.domain ∧ (T.sites ∩ Ω T.level).Nonempty ∧
    (T.sites ∩ Z T.level).Nonempty

/-- **A boundary term of the levels `1, …, k` stored in the region `X⁻`**: its sites lie in
`X⁻` (CMP 122 (1989) 355, p. 379). -/
def IsStoredIn (Ω Z : ℕ → Set (ι → ZMod t)) (k : ℕ) (Xm : Set (ι → ZMod t))
    (T : StoredTerm (ι := ι) t M L) : Prop :=
  1 ≤ T.level ∧ T.level ≤ k ∧ IsBoundaryDomain Ω Z T ∧ T.sites ⊆ Xm

variable {A : Type*} [CStarAlgebra A] [NeZero t] (proj : A →L[ℂ] A)

/-- **The stored old action** `V(X⁻)` (CMP 122 (1989) 355, (1.71), p. 379): the sum of the
boundary terms of the levels `1, …, k` (CMP 119 (2.40)–(2.41)) localized in `X⁻`. -/
noncomputable def storedAction (B : EffectiveActionData ι A t M L) (Ω Z : ℕ → Set (ι → ZMod t))
    (k : ℕ) (Xm : Set (ι → ZMod t)) (U : LatticeLink (ι → ZMod t) ι → unitary A) : ℂ :=
  ∑ j ∈ Icc 1 k, ∑ᶠ (X : Finset (ι → ZMod (cubeCount t M L j)))
    (_ : IsStoredIn Ω Z k Xm (⟨j, X⟩ : StoredTerm t M L)),
    (⟨j, X⟩ : StoredTerm t M L).value proj B U

/-- The links meeting a region and the staples through them. -/
def regionReadLinks (Xm : Set (ι → ZMod t)) : Set (LatticeLink (ι → ZMod t) ι) :=
  {m | ∃ l : LatticeLink (ι → ZMod t) ι, l.Meets (Pi.single · 1) Xm ∧
    (m = l ∨ m ∈ stapleLinks l)}

omit [Fintype ι] [LinearOrder ι] [NeZero t] [CStarAlgebra A] in
/-- The read set of a term stored in `X⁻` lies in the read set of `X⁻`. -/
theorem StoredTerm.readLinks_subset {T : StoredTerm (ι := ι) t M L} {Xm : Set (ι → ZMod t)}
    (hT : T.sites ⊆ Xm) : T.readLinks ⊆ regionReadLinks Xm := by
  rintro m ⟨l, hl, hm⟩
  refine ⟨l, ?_, hm⟩
  rcases hl with hl | hl
  · exact Or.inl (hT hl)
  · exact Or.inr (hT hl)

omit [LinearOrder ι] [NeZero t] in
/-- **`V(X⁻)` reads the field only near `X⁻`** (CMP 122 (1989) 355, p. 379, "depending on the
configuration … localized in `X⁻`"): if the boundary data are local at the levels `1, …, k`,
two fields equal on the links meeting `X⁻` and the staples through them have the same stored
action. -/
theorem storedAction_congr {B : EffectiveActionData ι A t M L} {k : ℕ}
    (hB : ∀ j, 1 ≤ j → j ≤ k → B.IsLocalAt j) {Ω Z : ℕ → Set (ι → ZMod t)}
    {Xm : Set (ι → ZMod t)} {U U' : LatticeLink (ι → ZMod t) ι → unitary A}
    (h : ∀ m ∈ regionReadLinks Xm, U m = U' m) :
    storedAction proj B Ω Z k Xm U = storedAction proj B Ω Z k Xm U' := by
  refine sum_congr rfl fun j hj ↦ finsum_congr fun X ↦ finsum_congr fun hX ↦ ?_
  have hj' := mem_Icc.1 hj
  exact StoredTerm.value_congr _ proj (hB j hj'.1 hj'.2) fun m hm ↦
    h m (StoredTerm.readLinks_subset hX.2.2.2 hm)

end Stored

/-! ### The preparation constituents -/

section Preparation

variable {t M L : ℕ}

/-- **The localization domains of the constituent `ℂ_k^{(n+1)}`** (CMP 122 (1989) 175, (1.63)):
a domain `X ∈ 𝒟_m` of a level `m ≥ j + 1`, with `X ⊆ Ωᶜ_{m+1}`, `X ∩ Ω_m ≠ ∅`, meeting the collar
`R = Z_{j+1} ∖ Z″_{j+1}` of the integration of stage `n + 1` (`j = h + n`). -/
def IsPreparationDomain (Ω : ℕ → Set (ι → ZMod t)) (R : Set (ι → ZMod t)) (j : ℕ)
    (T : StoredTerm (ι := ι) t M L) : Prop :=
  j + 1 ≤ T.level ∧ IsLocalizationDomain _ T.domain ∧ T.sites ⊆ (Ω (T.level + 1))ᶜ ∧
    (T.sites ∩ Ω T.level).Nonempty ∧ (T.sites ∩ R).Nonempty

omit [Fintype ι] [DecidableEq ι] [LinearOrder ι] in
/-- **The level of a set of sites is determined** for a decreasing sequence of domains: a set
lying outside `Ω_{m+1}` and meeting `Ω_m` determines `m`. -/
theorem level_eq_of_subset_compl {Ω : ℕ → Set (ι → ZMod t)} (hΩ : Antitone Ω)
    {S : Set (ι → ZMod t)} {m m' : ℕ} (h₁ : S ⊆ (Ω (m + 1))ᶜ) (h₂ : (S ∩ Ω m).Nonempty)
    (h₁' : S ⊆ (Ω (m' + 1))ᶜ) (h₂' : (S ∩ Ω m').Nonempty) : m = m' := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨x, hxS, hx⟩ := h₂'
    exact h₁ hxS (hΩ (show m + 1 ≤ m' by omega) hx)
  · obtain ⟨x, hxS, hx⟩ := h₂
    exact h₁' hxS (hΩ (show m' + 1 ≤ m by omega) hx)

omit [Fintype ι] [LinearOrder ι] in
/-- **The level of a preparation domain is determined by its sites.** -/
theorem IsPreparationDomain.level_eq {Ω : ℕ → Set (ι → ZMod t)} (hΩ : Antitone Ω)
    {R : Set (ι → ZMod t)} {j j' : ℕ} {T T' : StoredTerm (ι := ι) t M L}
    (hT : IsPreparationDomain Ω R j T) (hT' : IsPreparationDomain Ω R j' T')
    (h : T.sites = T'.sites) : T.level = T'.level :=
  level_eq_of_subset_compl hΩ hT.2.2.1 hT.2.2.2.1 (h ▸ hT'.2.2.1) (h ▸ hT'.2.2.2.1)

/-- **The collar of the integration of stage `n + 1`** (CMP 122 (1989) 175, p. 179 and (1.60);
[CA] Def 4.18 (4.18.c)): `Z_{j+1} ∖ Z″_{j+1}` inside `Z`, with `Z_i = Λ_iᶜ` the large-field regions
of the label in force and `Z″_i = Ω″ᶜ_i` those of the prepared sequence. -/
def preparationCollar (Λ Ωpp : ℕ → Set (ι → ZMod t)) (Z : Set (ι → ZMod t)) (j : ℕ) :
    Set (ι → ZMod t) :=
  Z ∩ (Λ (j + 1))ᶜ ∩ Ωpp (j + 1)

variable {F : Type*} [AddCommMonoid F]

/-- **The boundary terms created by the preparation** (CMP 122 (1989) 175, (1.61)):
`𝔹_k^{(n)} = ∑_{i = 1}^n ℂ_k^{(i)}`, the one-step contributions `ℂ_k^{(i)}`. -/
def preparationBoundary (C : ℕ → F) (n : ℕ) : F :=
  ∑ i ∈ Icc 1 n, C i

/-- **(1.62)**: `𝔹_k^{(n+1)} = 𝔹_k^{(n)} + ℂ_k^{(n+1)}`. -/
theorem preparationBoundary_succ (C : ℕ → F) (n : ℕ) :
    preparationBoundary C (n + 1) = preparationBoundary C n + C (n + 1) := by
  simp only [preparationBoundary]
  rw [sum_Icc_succ_top (by omega)]

end Preparation

/-! ### The readers of a cube -/

section Readers

variable {Nc : ℕ}

/-- **A reader of a cube**: a localization domain containing it (the domains `Y ∈ 𝒟_k` of the
terms `𝐕_k(Y)` of CMP 116 (1988) 1, (1.33), (1.41), that read a fluctuation variable of the
cube). -/
def IsCubeReader (c : ι → ZMod Nc) (n : ℕ) (Y : Finset (ι → ZMod Nc)) : Prop :=
  c ∈ Y ∧ #Y = n ∧ IsLocalizationDomain Nc Y

omit [LinearOrder ι] in
/-- **The readers of a cube are few** (the complete-atom count of the old-term resummation): at
most `(2 d)^{2 (n - 1)}` localization domains of `n` cubes contain a given cube. -/
theorem ncard_isCubeReader_le [NeZero Nc] (c : ι → ZMod Nc) (n : ℕ) :
    {Y | IsCubeReader c n Y}.ncard ≤ (2 * Fintype.card ι) ^ (2 * (n - 1)) := by
  classical
  set G := SimpleGraph.addCayley (Set.range fun i : ι ↦ Pi.single i (1 : ZMod Nc))
  have hset : {Y | IsCubeReader c n Y} = ↑(G.animals c n) := by
    ext Y
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, SimpleGraph.mem_animals, IsCubeReader,
      IsLocalizationDomain, G]
  rw [hset, Set.ncard_coe_finset]
  exact SimpleGraph.card_animals_le (fun v ↦ SimpleGraph.degree_addCayley_range_single_le v) c n

end Readers

end LatticeGauge.LargeField
