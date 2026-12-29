/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.LargeField.DomainStep
public import GibbsMeasure.Mathlib.Combinatorics.SimpleGraph.Animal
public import GibbsMeasure.Model.LatticeGauge.LargeField.Regions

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

**Filing and summation** (the analytic halves that read no background field). Single-label
bounded-overlap filing (RS11 Lemma 5.3, `sum_filter_mul_exp_le_of_overlap`), and the uniform
summability of the readers of a cube, `∑_{Y ∋ q} e^{-c|Y|} ≤ 2 e^{-c}` if `(2d)² e^{-c} ≤ 1/2`
(`sum_isLocalizationDomain_mem_exp_le`). With the decoupling expansion of the carrier
(`sum_powerset_mixedFwdDiff`, `norm_mixedFwdDiff_le_exp`: pieces bounded by `K e^{-(κ₁-1)|Y|}`)
these give the cube norm (RS11 (2.4)) of the re-expanded pieces of one term once the term is
holomorphic and bounded on the polydisc of its decoupling parameters, which is where `U_k(·)`
enters.

**The localizations of the background presentations** (CMP 122 (1989) 355, (1.61)–(1.64),
pp. 373–375). A term with domain `X` is re-expanded through the three representations of the
background fields, each followed by a localization over domains `Y′_{i+1}` whose components are
localization domains containing a component of `Λ` and meeting the boundary layer of `Y_i`
(`LocalizationChain`, `LocalizationChain.IsAdmissible`); the term then reads `U_k` on
`Y₄ = Y₁ ∪ Y′₂ ∪ Y′₃ ∪ Y′₄` (`LocalizationChain.final`). Its label grows by at most `c` per cube of
the localizations (`LocalizationChain.torusTreeLength_final_le`, from
`torusTreeLength_union_biUnion_le`): the label-length field of the (R) old-term link.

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

/-! ### Filing and the cube norm of the readers -/

section Filing

/-- **Single-label bounded-overlap filing** (RS11 `old_terms.md` Lemma 5.3,
`cubeNorm_le_of_singleLabel_overlap`): if every coefficient of `B` has norm at most `a` and label
length at most `D₀`, and at most `ν` labels contain each cube, then the cube sum of
`‖f_b‖ e^{r d(D_b)}` over the labels containing a cube is at most `ν a e^{r D₀}`. -/
theorem sum_filter_mul_exp_le_of_overlap {β C : Type*} (B : Finset β) (D : β → Set C)
    (nrm len : β → ℝ) {a r D₀ : ℝ} {ν : ℕ} (hr : 0 ≤ r)
    (hN : ∀ b ∈ B, nrm b ≤ a) (hlen : ∀ b ∈ B, len b ≤ D₀) (Q : C)
    [DecidablePred fun b ↦ Q ∈ D b] (hν : #(B.filter fun b ↦ Q ∈ D b) ≤ ν) (ha : 0 ≤ a) :
    ∑ b ∈ B.filter (fun b ↦ Q ∈ D b), nrm b * Real.exp (r * len b) ≤
      ν * (a * Real.exp (r * D₀)) := by
  calc ∑ b ∈ B.filter (fun b ↦ Q ∈ D b), nrm b * Real.exp (r * len b)
      ≤ ∑ _b ∈ B.filter (fun b ↦ Q ∈ D b), a * Real.exp (r * D₀) := by
        refine sum_le_sum fun b hb ↦ ?_
        have hb' := (mem_filter.1 hb).1
        have he : Real.exp (r * len b) ≤ Real.exp (r * D₀) :=
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hlen b hb') hr)
        calc nrm b * Real.exp (r * len b) ≤ a * Real.exp (r * len b) :=
              mul_le_mul_of_nonneg_right (hN b hb') (Real.exp_pos _).le
          _ ≤ a * Real.exp (r * D₀) := mul_le_mul_of_nonneg_left he ha
    _ = #(B.filter fun b ↦ Q ∈ D b) * (a * Real.exp (r * D₀)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ ν * (a * Real.exp (r * D₀)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hν) (by positivity)

variable {Nc : ℕ}

open Classical in
omit [LinearOrder ι] in
/-- **The weighted readers of a cube are summable uniformly** (the complete-atom summation of the
old-term resummation, RS8 Theorem 6.3, for the localization domains of CMP 116 (1.33), (1.41)):
if `(2d)² e^{-c} ≤ 1/2`, the localization domains containing a cube `q` weighted by `e^{-c|Y|}`
sum to at most `2 e^{-c}`, uniformly in the volume. -/
theorem sum_isLocalizationDomain_mem_exp_le [NeZero Nc] (q : ι → ZMod Nc) {c : ℝ}
    (hc : ((2 * Fintype.card ι : ℕ) : ℝ) ^ 2 * Real.exp (-c) ≤ 1 / 2) :
    ∑ Y ∈ (univ : Finset (Finset (ι → ZMod Nc))).filter
        (fun Y ↦ q ∈ Y ∧ IsLocalizationDomain Nc Y), Real.exp (-c * #Y) ≤ 2 * Real.exp (-c) := by
  set T := (univ : Finset (Finset (ι → ZMod Nc))).filter (fun Y ↦ q ∈ Y ∧ IsLocalizationDomain Nc Y)
  set Nmax := Fintype.card (ι → ZMod Nc)
  have hmaps : ∀ Y ∈ T, #Y ∈ range (Nmax + 1) := fun Y _ ↦
    mem_range.2 (Nat.lt_succ_of_le (card_le_univ Y))
  rw [← sum_fiberwise_of_maps_to hmaps]
  set ρ : ℝ := ((2 * Fintype.card ι : ℕ) : ℝ) ^ 2 * Real.exp (-c)
  have hρ0 : 0 ≤ ρ := by positivity
  have hfiber : ∀ n ∈ range (Nmax + 1), ∑ Y ∈ T with #Y = n, Real.exp (-c * #Y) ≤
      (if n = 0 then 0 else Real.exp (-c) * (1 / 2) ^ (n - 1)) := by
    intro n _
    have hsum : ∑ Y ∈ T with #Y = n, Real.exp (-c * #Y) =
        #(T.filter fun Y ↦ #Y = n) * Real.exp (-c * n) := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine sum_congr rfl fun Y hY ↦ ?_
      rw [(mem_filter.1 hY).2]
    rw [hsum]
    have hcard : #(T.filter fun Y ↦ #Y = n) ≤ (2 * Fintype.card ι) ^ (2 * (n - 1)) := by
      have h := ncard_isCubeReader_le (ι := ι) q n
      have he : {Y | IsCubeReader q n Y} = ↑(T.filter fun Y ↦ #Y = n) := by
        ext Y
        simp only [IsCubeReader, Set.mem_ofPred_eq, coe_filter, T, mem_filter, mem_univ,
          true_and]
        tauto
      rwa [he, Set.ncard_coe_finset] at h
    split_ifs with hn
    · subst hn
      have hempty : T.filter (fun Y ↦ #Y = 0) = ∅ := by
        refine filter_eq_empty_iff.2 fun Y hY hY0 ↦ ?_
        rw [card_eq_zero] at hY0
        subst hY0
        simp [T] at hY
      rw [hempty, card_empty, Nat.cast_zero, zero_mul]
    · have hcard' : (#(T.filter fun Y ↦ #Y = n) : ℝ) ≤
          ((2 * Fintype.card ι : ℕ) : ℝ) ^ (2 * (n - 1)) := by exact_mod_cast hcard
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      have e1 : Real.exp (-c * ((m + 1 : ℕ) : ℝ)) = Real.exp (-c) * Real.exp (-c) ^ m := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1
        push_cast
        ring
      have e2 : ((2 * Fintype.card ι : ℕ) : ℝ) ^ (2 * (m + 1 - 1)) * Real.exp (-c) ^ m = ρ ^ m := by
        simp only [ρ, Nat.add_sub_cancel, mul_pow, pow_mul]
      have hρm : ρ ^ m ≤ (1 / 2) ^ m := pow_le_pow_left₀ hρ0 hc m
      calc (#(T.filter fun Y ↦ #Y = m + 1) : ℝ) * Real.exp (-c * ((m + 1 : ℕ) : ℝ))
          ≤ ((2 * Fintype.card ι : ℕ) : ℝ) ^ (2 * (m + 1 - 1)) *
              (Real.exp (-c) * Real.exp (-c) ^ m) := by
            rw [e1]
            exact mul_le_mul_of_nonneg_right hcard' (by positivity)
        _ = Real.exp (-c) * ρ ^ m := by rw [← e2]; ring
        _ ≤ Real.exp (-c) * (1 / 2) ^ (m + 1 - 1) := by
            rw [Nat.add_sub_cancel]
            exact mul_le_mul_of_nonneg_left hρm (Real.exp_pos _).le
  calc ∑ n ∈ range (Nmax + 1), ∑ Y ∈ T with #Y = n, Real.exp (-c * #Y)
      ≤ ∑ n ∈ range (Nmax + 1), (if n = 0 then 0 else Real.exp (-c) * (1 / 2) ^ (n - 1)) :=
        sum_le_sum hfiber
    _ = ∑ m ∈ range Nmax, Real.exp (-c) * (1 / 2) ^ m := by
        rw [sum_range_succ']
        simp
    _ = Real.exp (-c) * ∑ m ∈ range Nmax, (1 / 2 : ℝ) ^ m := by rw [mul_sum]
    _ ≤ Real.exp (-c) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (Real.exp_pos _).le
    _ = 2 * Real.exp (-c) := by ring

end Filing

/-! ### The localizations of the background presentations -/

section Localization

variable {Nc : ℕ}

omit [LinearOrder ι] in
open scoped ENNReal in
/-- **Attaching localization domains to a set of cubes lengthens it little** (the label growth of
the localizations of CMP 122 (1989) 355, (1.61)–(1.64), RS11 `old_terms.md` (2.2)): if every
piece of `P` is a localization domain meeting `A`, then `d(A ∪ ⋃ P) ≤ d(A) + c ∑_{C ∈ P} #C` for
every natural `c ≥ max (1, √(d + 3))`, with `d` the torus tree length. -/
theorem torusTreeLength_union_biUnion_le {A : Finset (ι → ZMod Nc)}
    {P : Finset (Finset (ι → ZMod Nc))}
    (hP : ∀ C ∈ P, IsLocalizationDomain Nc C ∧ (C ∩ A).Nonempty) {c : ℕ}
    (hc : ENNReal.ofReal √(Fintype.card ι + 3) ≤ c) (hc1 : 1 ≤ c) :
    EuclideanSpace.torusTreeLength Nc (A ∪ P.biUnion id) ≤
      EuclideanSpace.torusTreeLength Nc A + c * ∑ C ∈ P, (#C : ℝ≥0∞) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert C P hCP ih =>
    have hC := hP C (mem_insert_self C P)
    have ih' := ih fun C' hC' ↦ hP C' (mem_insert_of_mem hC')
    obtain ⟨z, hz⟩ := hC.2
    obtain ⟨hzC, hzA⟩ := mem_inter.1 hz
    have hU : A ∪ (insert C P).biUnion id = (A ∪ P.biUnion id) ∪ C := by
      rw [biUnion_insert, id]
      ext x
      simp only [mem_union]
      tauto
    have h1 := EuclideanSpace.torusTreeLength_union_le (N := Nc) (A := A ∪ P.biUnion id) (B := C)
      (mem_union_left _ hzA) hzC (Or.inl rfl) hc
    have h2 := EuclideanSpace.torusTreeLength_add_one_le_card hC.1
    obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    have hcard : 1 ≤ #C := card_pos.2 ⟨z, hzC⟩
    have h3 : (#C : ℝ≥0∞) + c' ≤ ((c' + 1 : ℕ) : ℝ≥0∞) * #C := by
      have : #C + c' ≤ (c' + 1) * #C := by nlinarith
      exact_mod_cast this
    have h4 : EuclideanSpace.torusTreeLength Nc C + ((c' + 1 : ℕ) : ℝ≥0∞) ≤
        ((c' + 1 : ℕ) : ℝ≥0∞) * #C := by
      calc EuclideanSpace.torusTreeLength Nc C + ((c' + 1 : ℕ) : ℝ≥0∞)
          = (EuclideanSpace.torusTreeLength Nc C + 1) + c' := by push_cast; ring
        _ ≤ #C + c' := by gcongr
        _ ≤ _ := h3
    rw [hU, sum_insert hCP]
    calc EuclideanSpace.torusTreeLength Nc (A ∪ P.biUnion id ∪ C)
        ≤ EuclideanSpace.torusTreeLength Nc (A ∪ P.biUnion id) +
            EuclideanSpace.torusTreeLength Nc C + ((c' + 1 : ℕ) : ℝ≥0∞) := h1
      _ ≤ EuclideanSpace.torusTreeLength Nc A + ((c' + 1 : ℕ) : ℝ≥0∞) * ∑ C ∈ P, (#C : ℝ≥0∞) +
            ((c' + 1 : ℕ) : ℝ≥0∞) * #C := by
          rw [add_assoc]
          exact add_le_add ih' h4
      _ = _ := by ring

variable (Nc) in
/-- **The localization chain of a term** (CMP 122 (1989) 355, (1.61)–(1.64), pp. 373–375): the
domain `Y₁` of the term and the components of the three localization domains `Y′₂, Y′₃, Y′₄` of
the expansions of the background fields `U″_k = U(𝐁″_k(Y₁), ·)`, `U₁ = U(𝐁₁(Y₂), ·)`,
`U_{k,Λ} = U(𝐁_k(Y₃), ·)`; `Y_{i+1} = Y_i ∪ Y′_{i+1}`. -/
structure LocalizationChain where
  /-- The domain `Y₁`. -/
  base : Finset (ι → ZMod Nc)
  /-- The components of `Y′₂`. -/
  piece₂ : Finset (Finset (ι → ZMod Nc))
  /-- The components of `Y′₃`. -/
  piece₃ : Finset (Finset (ι → ZMod Nc))
  /-- The components of `Y′₄`. -/
  piece₄ : Finset (Finset (ι → ZMod Nc))

namespace LocalizationChain

variable (Y : LocalizationChain (ι := ι) Nc)

/-- `Y₂ = Y₁ ∪ Y′₂`. -/
def stage₂ : Finset (ι → ZMod Nc) := Y.base ∪ Y.piece₂.biUnion id

/-- `Y₃ = Y₂ ∪ Y′₃`. -/
def stage₃ : Finset (ι → ZMod Nc) := Y.stage₂ ∪ Y.piece₃.biUnion id

/-- **The localization domain** `Y₄ = Y₁ ∪ Y′₂ ∪ Y′₃ ∪ Y′₄` of the term after the three
expansions: it depends on the background field `U_k` restricted to `Y₄` (p. 375). -/
def final : Finset (ι → ZMod Nc) := Y.stage₃ ∪ Y.piece₄.biUnion id

/-- **The number of cubes of the localizations** `|Y′₂| + |Y′₃| + |Y′₄|` (counted per component),
whose factor `exp(-(κ₁ - 1) M^{-d} |Y′_i|)` in (1.66) pays the label growth. -/
def pieceCount : ℕ :=
  ∑ C ∈ Y.piece₂, #C + ∑ C ∈ Y.piece₃, #C + ∑ C ∈ Y.piece₄, #C

/-- **An admissible chain** (CMP 122 (1989) 355, pp. 373–375): every component of `Y′_{i+1}` is a
localization domain containing a component of `Λ` (cells `regionComponent Λ x`) and meeting the
boundary layer of `Y_i`, a set of cubes `layer i ⊆ Y_i` (the layer `Y_i ∖ Y_i^0` where the
determining sets of the two representations differ). -/
def IsAdmissible (Λ : Set (ι → ZMod Nc)) (layer : ℕ → Finset (ι → ZMod Nc)) : Prop :=
  layer 1 ⊆ Y.base ∧ layer 2 ⊆ Y.stage₂ ∧ layer 3 ⊆ Y.stage₃ ∧
    (∀ C ∈ Y.piece₂, IsLocalizationDomain Nc C ∧ (∃ x ∈ Λ, regionComponent Λ x ⊆ C) ∧
      (C ∩ layer 1).Nonempty) ∧
    (∀ C ∈ Y.piece₃, IsLocalizationDomain Nc C ∧ (∃ x ∈ Λ, regionComponent Λ x ⊆ C) ∧
      (C ∩ layer 2).Nonempty) ∧
    (∀ C ∈ Y.piece₄, IsLocalizationDomain Nc C ∧ (∃ x ∈ Λ, regionComponent Λ x ⊆ C) ∧
      (C ∩ layer 3).Nonempty)

omit [LinearOrder ι] in
open scoped ENNReal in
/-- **The label length of an admissible chain** (RS11 (2.2), `d(A_y) ≤ d(A_F) + c_ℓ q(y)` for the
(R) old-term link): `d(Y₄) ≤ d(Y₁) + c (|Y′₂| + |Y′₃| + |Y′₄|)`. -/
theorem torusTreeLength_final_le {Λ : Set (ι → ZMod Nc)} {layer : ℕ → Finset (ι → ZMod Nc)}
    (hY : Y.IsAdmissible Λ layer) {c : ℕ}
    (hc : ENNReal.ofReal √(Fintype.card ι + 3) ≤ c) (hc1 : 1 ≤ c) :
    EuclideanSpace.torusTreeLength Nc Y.final ≤
      EuclideanSpace.torusTreeLength Nc Y.base + c * Y.pieceCount := by
  obtain ⟨h1, h2, h3, hp₂, hp₃, hp₄⟩ := hY
  have meet : ∀ {S T : Finset (ι → ZMod Nc)}, T ⊆ S → ∀ C : Finset (ι → ZMod Nc),
      (C ∩ T).Nonempty → (C ∩ S).Nonempty := fun hTS C ⟨z, hz⟩ ↦
    ⟨z, mem_inter.2 ⟨(mem_inter.1 hz).1, hTS (mem_inter.1 hz).2⟩⟩
  have e₂ := torusTreeLength_union_biUnion_le (A := Y.base) (P := Y.piece₂)
    (fun C hC ↦ ⟨(hp₂ C hC).1, meet h1 C (hp₂ C hC).2.2⟩) hc hc1
  have e₃ := torusTreeLength_union_biUnion_le (A := Y.stage₂) (P := Y.piece₃)
    (fun C hC ↦ ⟨(hp₃ C hC).1, meet h2 C (hp₃ C hC).2.2⟩) hc hc1
  have e₄ := torusTreeLength_union_biUnion_le (A := Y.stage₃) (P := Y.piece₄)
    (fun C hC ↦ ⟨(hp₄ C hC).1, meet h3 C (hp₄ C hC).2.2⟩) hc hc1
  calc EuclideanSpace.torusTreeLength Nc Y.final
      ≤ EuclideanSpace.torusTreeLength Nc Y.stage₃ + c * ∑ C ∈ Y.piece₄, (#C : ℝ≥0∞) := e₄
    _ ≤ (EuclideanSpace.torusTreeLength Nc Y.stage₂ + c * ∑ C ∈ Y.piece₃, (#C : ℝ≥0∞)) +
          c * ∑ C ∈ Y.piece₄, (#C : ℝ≥0∞) := add_le_add e₃ le_rfl
    _ ≤ ((EuclideanSpace.torusTreeLength Nc Y.base + c * ∑ C ∈ Y.piece₂, (#C : ℝ≥0∞)) +
          c * ∑ C ∈ Y.piece₃, (#C : ℝ≥0∞)) + c * ∑ C ∈ Y.piece₄, (#C : ℝ≥0∞) :=
          add_le_add (add_le_add e₂ le_rfl) le_rfl
    _ = EuclideanSpace.torusTreeLength Nc Y.base + c * Y.pieceCount := by
        simp only [pieceCount]
        push_cast
        ring

end LocalizationChain

end Localization

end LatticeGauge.LargeField
