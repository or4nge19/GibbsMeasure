/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina
-/
module

public import GibbsMeasure.Mathlib.LinearAlgebra.ExteriorAlgebra.CutLocalization

/-!
# Ordered inclusions of cut matrices

Order embeddings preserve the signs of ordered exterior products. Relabelling and
the signed Fock tensor product therefore restrict along these inclusions without
an additional phase. All matrices use the existing finite-subset occupation bases.
-/

@[expose] public section

open Finset Matrix

namespace ExteriorAlgebra

variable {R I J K : Type*} [CommRing R] [LinearOrder I] [LinearOrder J] [LinearOrder K]

/-- An ordered inclusion preserves the sign for merging two ordered products. -/
theorem reorderSign_map_orderEmbedding (f : J ↪o K) (s t : Finset J) :
    (reorderSign (s.map f.toEmbedding) (t.map f.toEmbedding) : R) = reorderSign s t := by
  have hlt (a b : J) : f.toEmbedding a < f.toEmbedding b ↔ a < b := f.lt_iff_lt
  simp only [reorderSign, Finset.prod_map, Finset.filter_map, Function.comp_def, hlt,
    Finset.card_map]

/-- An ordered inclusion introduces no inversions after an arbitrary mode embedding. -/
theorem invSign_trans_orderEmbedding (e : I ↪ J) (f : J ↪o K) (s : Finset I) :
    (invSign (e.trans f.toEmbedding) s : R) = invSign e s := by
  have hlt (a b : J) : f.toEmbedding a < f.toEmbedding b ↔ a < b := f.lt_iff_lt
  simp only [invSign, Function.Embedding.trans_apply, hlt]

/-- Restricting the relabelled matrix along an ordered inclusion recovers the same
relabelled matrix on the smaller mode set. -/
theorem fockMap_trans_orderEmbedding [Fintype I] (e : I ↪ J) (f : J ↪o K)
    (M : Matrix (Finset I) (Finset I) R) (s t : Finset J) :
    fockMap (e.trans f.toEmbedding) M (s.map f.toEmbedding) (t.map f.toEmbedding) =
      fockMap e M s t := by
  have hmap (a : Finset I) :
      a.map (e.trans f.toEmbedding) = (a.map e).map f.toEmbedding :=
    (Finset.map_map e f.toEmbedding a).symm
  simp only [fockMap, Matrix.of_apply, hmap, (Finset.map_injective f.toEmbedding).eq_iff,
    invSign_trans_orderEmbedding]

/-- Signed Fock tensor products restrict naturally along ordered mode inclusions. -/
theorem fockTensor_map_orderEmbedding (f : J ↪o K) (Λ : Finset J)
    (T M : Matrix (Finset K) (Finset K) R) (s t : Finset J) :
    fockTensor (Λ.map f.toEmbedding) T M (s.map f.toEmbedding) (t.map f.toEmbedding) =
      fockTensor Λ (T.submatrix (fun a ↦ a.map f.toEmbedding)
        (fun a ↦ a.map f.toEmbedding))
        (M.submatrix (fun a ↦ a.map f.toEmbedding) (fun a ↦ a.map f.toEmbedding)) s t := by
  simp only [fockTensor, Matrix.of_apply, ← Finset.map_inter, ← Finset.map_sdiff,
    reorderSign_map_orderEmbedding, Matrix.submatrix_apply]

end ExteriorAlgebra
