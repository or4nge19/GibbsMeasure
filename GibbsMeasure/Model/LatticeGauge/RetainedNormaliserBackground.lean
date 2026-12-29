/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Model.LatticeGauge.RetainedNormaliser

/-!
# New averages at two backgrounds

The new averages of a gauge transform `h · V` at a background `U` are the gauge transform of
the new averages of `V` at a second background `U₁` by the product `a_U(h · V)⁻¹ h a_{U₁}(V)`
of the two normalisers (Bałaban, CMP 98 (1985), p. 31, (89)–(91)). This file owns that identity
and the transfer of new data on every retained bond, entering and leaving bonds included, from
the products on the level sites. At `U₁ = U`, `V₀ = V` and `h₀ = 1` the transfer is
`towerNewAverage_gaugeTransform_eq_of_relative_normalizer`.
-/

@[expose] public section

open Complex NormedSpace

namespace LatticeGauge

variable {ι A : Type*} [CStarAlgebra A] [Fintype ι] [LinearOrder ι]
  {L N K : ℕ} [NeZero L] [NeZero N]
  (F : (ι → ℤ) → Finset (List (ι × Bool)))
  (U U₁ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)

/-- The new averages of `h · V` at the background `U` are the new averages of `V` at the
background `U₁`, transformed by `a_U(h · V)⁻¹ h a_{U₁}(V)` on every level `i ≤ K`. This is
the normaliser identity of Bałaban, CMP 98 (1985), p. 31, (89)–(91), at two backgrounds. -/
theorem towerNewAverage_gaugeTransform_eq_gaugeTransform_towerNewAverage
    (h : (ι → ZMod (towerSize L N K)) → unitary A)
    (V : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {i : ℕ} (hi : i ≤ K) :
    towerNewAverage F U
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) i =
      gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1))
        ((towerNewNormalizer F U
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) i)⁻¹ *
          levelGaugeN A L N K h i * towerNewNormalizer F U₁ V i)
        (towerNewAverage F U₁ V i) := by
  rw [towerNewAverage_eq_gaugeTransform F U _ i, levelFieldN_gaugeTransform h V hi,
    towerNewAverage_eq_gaugeTransform F U₁ V i, ← gaugeTransform_mul, ← gaugeTransform_mul]
  congr 1
  group

/-- Equal normaliser products at two backgrounds transfer the new data on every retained bond.
If `a_U(h · V)⁻¹ h a_{U₁}(V)` and `a_U(h₀ · V₀)⁻¹ h₀ a_{U₁}(V₀)` agree on the level sites, and the
new data of `V` and `V₀` at `U₁` agree on the retained bonds, then the new data of `h · V` and
`h₀ · V₀` at `U` agree there. Finest exterior endpoints carry equal gauges. At an entering
endpoint the one-step recursion of CMP 98 (1985), p. 31, (89)–(91), reads only the next finer
block, whose links are retained. -/
theorem towerNewAverage_gaugeTransform_eq_of_background_normalizer
    {M : ℕ} {ϱ : ℝ} {Ω : ℕ → Finset (ι → ZMod (towerSize L N K))}
    (hΩ : IsDomainSequence L N K M ϱ Ω) (hϱ : 2 * Fintype.card ι * L ≤ ϱ)
    (hF : IsContourChoice F) (h h₀ : (ι → ZMod (towerSize L N K)) → unitary A)
    (V V₀ : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A)
    (hP : ∀ i ≤ K, ∀ z ∈ levelSites L N K Ω i,
      (towerNewNormalizer F U
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) i z)⁻¹ *
        levelGaugeN A L N K h i z * towerNewNormalizer F U₁ V i z =
      (towerNewNormalizer F U
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h₀ V₀) i z)⁻¹ *
        levelGaugeN A L N K h₀ i z * towerNewNormalizer F U₁ V₀ i z)
    (hV : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)),
      towerNewAverage F U₁ V i b.1 = towerNewAverage F U₁ V₀ i b.1)
    (hE : ∀ (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) z,
      (z = b.1.site ∨ z = b.1.target (Pi.single · 1)) → (i : ℕ) = K →
      z ∉ levelSites L N K Ω i → levelGaugeN A L N K h i z = levelGaugeN A L N K h₀ i z)
    (i : Fin (K + 1)) (b : ↥(retainedBonds L N K Ω i)) :
    towerNewAverage F U
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) i b.1 =
      towerNewAverage F U
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h₀ V₀) i b.1 := by
  let P : (j : ℕ) → (ι → ZMod (towerSize L N j)) → unitary A := fun j z ↦
    (towerNewNormalizer F U
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) j z)⁻¹ *
      levelGaugeN A L N K h j z * towerNewNormalizer F U₁ V j z
  let P₀ : (j : ℕ) → (ι → ZMod (towerSize L N j)) → unitary A := fun j z ↦
    (towerNewNormalizer F U
        (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h₀ V₀) j z)⁻¹ *
      levelGaugeN A L N K h₀ j z * towerNewNormalizer F U₁ V₀ j z
  have hid : ∀ j ≤ K, ∀ l, towerNewAverage F U
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) j l =
        P j l.site * towerNewAverage F U₁ V j l * (P j (l.target (Pi.single · 1)))⁻¹ :=
    fun j hj l ↦ congrFun
      (towerNewAverage_gaugeTransform_eq_gaugeTransform_towerNewAverage F U U₁ h V hj) l
  have hid₀ : ∀ j ≤ K, ∀ l, towerNewAverage F U
      (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h₀ V₀) j l =
        P₀ j l.site * towerNewAverage F U₁ V₀ j l * (P₀ j (l.target (Pi.single · 1)))⁻¹ :=
    fun j hj l ↦ congrFun
      (towerNewAverage_gaugeTransform_eq_gaugeTransform_towerNewAverage F U U₁ h₀ V₀ hj) l
  have hrec : ∀ (g : (ι → ZMod (towerSize L N K)) → unitary A)
      (Y : LatticeLink (ι → ZMod (towerSize L N K)) ι → unitary A) {j : ℕ} (hj : j < K)
      (z : ι → ZMod (towerSize L N j)),
      (towerNewNormalizer F U
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g Y) j z)⁻¹ *
        levelGaugeN A L N K g j z * towerNewNormalizer F U₁ Y j z =
      (selfAdjoint.expUnitary (stepNewGauge F L (towerSize L N j)
          (levelFieldN A L N K U (j + 1)) (towerNewAverage F U
            (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g Y)
              (j + 1)) z))⁻¹ *
        ((towerNewNormalizer F U
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) g Y) (j + 1)
            (torusBlockCenter L (towerSize L N j) z))⁻¹ *
          levelGaugeN A L N K g (j + 1) (torusBlockCenter L (towerSize L N j) z) *
          towerNewNormalizer F U₁ Y (j + 1) (torusBlockCenter L (towerSize L N j) z)) *
        selfAdjoint.expUnitary (stepNewGauge F L (towerSize L N j)
          (levelFieldN A L N K U₁ (j + 1)) (towerNewAverage F U₁ Y (j + 1)) z) := by
    intro g Y j hj z
    rw [towerNewNormalizer_of_lt F U _ hj, towerNewNormalizer_of_lt F U₁ Y hj,
      levelGaugeN_succ g hj z]
    group
  have hend : ∀ (j : Fin (K + 1)) (c : ↥(retainedBonds L N K Ω j))
      (z : ι → ZMod (towerSize L N j)), (z = c.1.site ∨ z = c.1.target (Pi.single · 1)) →
      P j z = P₀ j z := by
    intro j c z hz
    by_cases hzj : z ∈ levelSites L N K Ω j
    · exact hP j (by omega) z hzj
    by_cases hj : (j : ℕ) < K
    · have hblk := (mem_levelSites_or_forall_of_mem_retainedBonds hΩ hϱ hj c.2 z hz).resolve_left
        hzj
      have hTB := towerIndex_succ_self_eq_torusBlockIndex (ι := ι) (L := L) (N := N) (j : ℕ)
      have hj1 : (j : ℕ) + 1 ≤ K := by omega
      have hc : torusBlockCenter L (towerSize L N j) z ∈
          levelSites L N K Ω ((j : ℕ) + 1) :=
        hblk _ ((hTB _).trans (torusBlockIndex_torusBlockCenter z))
      have hlink : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q, ∀ l ∈ pathLinks (Pi.single · 1)
          (torusBlockCenter L (towerSize L N j) z) Γ,
          l.site ∈ levelSites L N K Ω ((j : ℕ) + 1) ∧
            l.target (Pi.single · 1) ∈ levelSites L N K Ω ((j : ℕ) + 1) := by
        intro q hq Γ hΓ l hl
        obtain ⟨o, ho, -, rfl⟩ := mem_contourFamily.1 ((hF q).2 hΓ)
        obtain ⟨hs, ht⟩ :=
          torusBlockIndex_of_mem_pathLinks_axialWord ho z (mem_blockOffsets.1 hq) hl
        exact ⟨hblk _ ((hTB _).trans hs), hblk _ ((hTB _).trans ht)⟩
      have hVl : ∀ q ∈ blockOffsets L, ∀ Γ ∈ F q, ∀ l ∈ pathLinks (Pi.single · 1)
          (torusBlockCenter L (towerSize L N j) z) Γ,
          towerNewAverage F U₁ V ((j : ℕ) + 1) l = towerNewAverage F U₁ V₀ ((j : ℕ) + 1) l := by
        intro q hq Γ hΓ l hl
        obtain ⟨hs, ht⟩ := hlink q hq Γ hΓ l hl
        exact hV ⟨(j : ℕ) + 1, by omega⟩ ⟨l, mem_retainedBonds.2 ⟨Or.inl hs,
          notMem_levelInnerSites_of_mem_levelSites hΩ hj1 hs,
          notMem_levelInnerSites_of_mem_levelSites hΩ hj1 ht⟩⟩
      have hθ₁ : stepNewGauge F L (towerSize L N j) (levelFieldN A L N K U₁ ((j : ℕ) + 1))
          (towerNewAverage F U₁ V ((j : ℕ) + 1)) z =
          stepNewGauge F L (towerSize L N j) (levelFieldN A L N K U₁ ((j : ℕ) + 1))
            (towerNewAverage F U₁ V₀ ((j : ℕ) + 1)) z :=
        stepNewGauge_congr F _ _ _ z fun q hq Γ hΓ ↦
          pathHolonomy_congr fun l hl ↦ hVl q hq Γ hΓ l hl
      have hθ : stepNewGauge F L (towerSize L N j) (levelFieldN A L N K U ((j : ℕ) + 1))
          (towerNewAverage F U (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) h V) ((j : ℕ) + 1)) z =
          stepNewGauge F L (towerSize L N j) (levelFieldN A L N K U ((j : ℕ) + 1))
            (towerNewAverage F U (gaugeTransform LatticeLink.site
              (LatticeLink.target (Pi.single · 1)) h₀ V₀) ((j : ℕ) + 1)) z := by
        refine stepNewGauge_congr F _ _ _ z fun q hq Γ hΓ ↦ pathHolonomy_congr fun l hl ↦ ?_
        obtain ⟨hs, ht⟩ := hlink q hq Γ hΓ l hl
        have hl₁ := hid ((j : ℕ) + 1) hj1 l
        have hl₀ := hid₀ ((j : ℕ) + 1) hj1 l
        have hps : P ((j : ℕ) + 1) l.site = P₀ ((j : ℕ) + 1) l.site := hP _ hj1 _ hs
        have hpt : P ((j : ℕ) + 1) (l.target (Pi.single · 1)) =
            P₀ ((j : ℕ) + 1) (l.target (Pi.single · 1)) := hP _ hj1 _ ht
        change towerNewAverage F U (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) h V) ((j : ℕ) + 1) l =
          towerNewAverage F U (gaugeTransform LatticeLink.site
            (LatticeLink.target (Pi.single · 1)) h₀ V₀) ((j : ℕ) + 1) l
        rw [hl₁, hl₀, hps, hpt, hVl q hq Γ hΓ l hl]
      have hpc : P ((j : ℕ) + 1) (torusBlockCenter L (towerSize L N j) z) =
          P₀ ((j : ℕ) + 1) (torusBlockCenter L (towerSize L N j) z) := hP _ hj1 _ hc
      change (towerNewNormalizer F U
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) j z)⁻¹ *
        levelGaugeN A L N K h j z * towerNewNormalizer F U₁ V j z =
        (towerNewNormalizer F U
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h₀ V₀) j z)⁻¹ *
        levelGaugeN A L N K h₀ j z * towerNewNormalizer F U₁ V₀ j z
      rw [hrec h V hj z, hrec h₀ V₀ hj z, hθ, hθ₁]
      change _ * P ((j : ℕ) + 1) (torusBlockCenter L (towerSize L N j) z) * _ =
        _ * P₀ ((j : ℕ) + 1) (torusBlockCenter L (towerSize L N j) z) * _
      rw [hpc]
    · have hle : K ≤ (j : ℕ) := by omega
      change (towerNewNormalizer F U
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h V) j z)⁻¹ *
        levelGaugeN A L N K h j z * towerNewNormalizer F U₁ V j z =
        (towerNewNormalizer F U
          (gaugeTransform LatticeLink.site (LatticeLink.target (Pi.single · 1)) h₀ V₀) j z)⁻¹ *
        levelGaugeN A L N K h₀ j z * towerNewNormalizer F U₁ V₀ j z
      simp only [towerNewNormalizer_of_le F U _ hle, towerNewNormalizer_of_le F U₁ _ hle,
        Pi.one_apply, inv_one, one_mul, mul_one]
      exact hE j c z hz (by omega) hzj
  rw [hid i (by omega) b.1, hid₀ i (by omega) b.1, hend i b _ (Or.inl rfl),
    hend i b _ (Or.inr rfl), hV i b]

end LatticeGauge

/-- info:
'LatticeGauge.towerNewAverage_gaugeTransform_eq_gaugeTransform_towerNewAverage' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewAverage_gaugeTransform_eq_gaugeTransform_towerNewAverage

/-- info:
'LatticeGauge.towerNewAverage_gaugeTransform_eq_of_background_normalizer' depends on
axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LatticeGauge.towerNewAverage_gaugeTransform_eq_of_background_normalizer
