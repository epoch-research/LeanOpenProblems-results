import Submission.TagFineDefs

/-! # Finite bounded integer labels for the prime channels -/

namespace Erdos138.TagFine
open Finset

/-- Transport a fibre certificate along an embedding of the actual palette. -/
noncomputable def QuadPath.pullback {k X : ℕ} {T U : Type*}
    {w : ℕ → T} {qval : ℕ → ℤ} (F : QuadPath k w qval X) (e : U ↪ T) (v : ℕ → U)
    (he : ∀ i < k, e (v i) = w i) : QuadPath k v qval X := by
  classical
  refine ⟨F.A, F.Apos, F.Abound, fun t => ?_⟩
  have hf : fiber k v t = fiber k w (e t) := by
    ext i
    by_cases hi : i < k
    · simp only [fiber, mem_filter, mem_range, hi, true_and, ←he i hi, EmbeddingLike.apply_eq_iff_eq]
    · simp [fiber, hi]
  rw [hf]
  exact F.enum (e t)

abbrev Palette (m M : ℕ) := Fin m → Fin M

@[simp] theorem card_palette (m M : ℕ) : Fintype.card (Palette m M) = M^m := by
  simp [Palette]

/-- Draw values from a finite palette while retaining ordinary integer coordinates. -/
def unpack {m M : ℕ} : Palette m M ↪ (Fin m → ℤ) where
  toFun u := fun i => (u i).val
  inj' := by
    intro x y h
    funext i
    apply Fin.ext
    have hi : ((x i).val : ℤ) = (y i).val := congrFun h i
    exact_mod_cast hi

/-- Reduction to a bounded tag. -/
def pack {m M : ℕ} (hM : 0 < M) (x : Fin m → ℤ) : Palette m M :=
  fun i => ⟨(x i).toNat % M, Nat.mod_lt _ hM⟩

lemma unpack_pack_of_bound {m M : ℕ} (hM : 0 < M) {x : Fin m → ℤ}
    (hx : ∀ i, 0 ≤ x i ∧ x i < M) : unpack (pack hM x) = x := by
  funext i
  change (((x i).toNat % M : ℕ) : ℤ) = x i
  have hx' := hx i
  have hlt : (x i).toNat < M := by omega
  rw [Nat.mod_eq_of_lt hlt, Int.toNat_of_nonneg (hx i).1]

/-- Tag geometry always outputs such a reduced coordinate. -/
theorem unpack_pack_emod {m M : ℕ} (hM : 0 < M) (x : Fin m → ℤ) :
    unpack (pack hM (fun i => x i % M)) = fun i => x i % M :=
  unpack_pack_of_bound hM fun i =>
    ⟨Int.emod_nonneg _ (by exact_mod_cast hM.ne'), Int.emod_lt_of_pos _ (by exact_mod_cast hM)⟩

/-- A `QuadPath` is unaffected by encoding all tags in the finite palette. -/
noncomputable def QuadPath.pack {m M k X : ℕ} {w : ℕ → Fin m → ℤ} {qval : ℕ → ℤ}
    (F : QuadPath k w qval X) (hM : 0 < M)
    (hw : ∀ i < k, ∀ r, 0 ≤ w i r ∧ w i r < M) :
    QuadPath k (fun i => TagFine.pack hM (w i)) qval X :=
  F.pullback unpack _ fun i hi => unpack_pack_of_bound hM (hw i hi)

/-- Apply bounded-tag encoding pointwise to a catalogue of length-`k` words. -/
noncomputable def packCatalogue {m M k : ℕ} (hM : 0 < M)
    (S : Finset (Fin k → Fin m → ℤ)) : Finset (Fin k → Palette m M) := by
  classical exact S.image (fun w i => pack hM (w i))

lemma card_packCatalogue_le {m M k : ℕ} (hM : 0 < M)
    (S : Finset (Fin k → Fin m → ℤ)) : (packCatalogue hM S).card ≤ S.card := by
  classical exact card_image_le

lemma mem_packCatalogue {m M k : ℕ} (hM : 0 < M)
    {S : Finset (Fin k → Fin m → ℤ)} {w : Fin k → Fin m → ℤ} (hw : w ∈ S) :
    (fun i => pack hM (w i)) ∈ packCatalogue hM S := by
  classical exact mem_image_of_mem _ hw

end Erdos138.TagFine
