import Submission.Erdos138Tier

/-! # Packaging arithmetic progressions as a finite family of signature tracks -/

namespace Erdos138.Tier
open Finset

/-- Evaluate both signatures on a single arithmetic progression. -/
def sample (F G : ℕ → ℕ) (k a d : ℕ) : Track k := fun i =>
  (F (a + i.val * d), G (a + i.val * d))

/-- Package the concrete arithmetic progressions in `[0,N)` as a finite family of signature
words for the three-tier coloring lemma. `E` represents any structural constraint on a word. -/
theorem trackCover {k N : ℕ} (hk : 2 ≤ k) (F G : ℕ → ℕ) (T : Finset (Fin k → ℕ))
    (E : Track k → Prop)
    (hap : ∀ a d : ℕ, 0 < d → (∀ i : Fin k, a + i.val * d < N) →
      first (sample F G k a d) ∈ T ∧ E (sample F G k a d)) :
    ∃ P : Finset (Track k), (P.image first).card ≤ T.card ∧ P.card ≤ N^2 ∧
      (∀ w ∈ P, E w) ∧ ∀ a d : ℕ, 0 < d → (∀ i : Fin k, a + i.val * d < N) →
        sample F G k a d ∈ P := by
  classical
  let I := (range N ×ˢ range N).filter (fun q => 0 < q.2 ∧ ∀ i : Fin k, q.1 + i.val * q.2 < N)
  let P := I.image (fun q => sample F G k q.1 q.2)
  have hs (w) (hw : w ∈ P) : first w ∈ T ∧ E w := by
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
    obtain ⟨hd, hm⟩ := (mem_filter.mp hq).2
    exact hap _ _ hd hm
  refine ⟨P, card_le_card ?_, ?_, fun w hw => (hs _ hw).2, ?_⟩
  · intro y hy
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact (hs _ hw).1
  · calc
      P.card ≤ I.card := card_image_le
      _ ≤ (range N ×ˢ range N).card := card_filter_le ..
      _ = N^2 := by simp [sq]
  · intro a d hd hm
    have h0 : a < N := by simpa using hm ⟨0,by omega⟩
    have h1 : a+d < N := by simpa using hm ⟨1,by omega⟩
    refine mem_image.mpr ⟨(a,d), mem_filter.mpr ⟨mem_product.mpr ?_, ⟨hd,hm⟩⟩, rfl⟩
    exact ⟨mem_range.mpr h0, mem_range.mpr (by omega)⟩

end Erdos138.Tier