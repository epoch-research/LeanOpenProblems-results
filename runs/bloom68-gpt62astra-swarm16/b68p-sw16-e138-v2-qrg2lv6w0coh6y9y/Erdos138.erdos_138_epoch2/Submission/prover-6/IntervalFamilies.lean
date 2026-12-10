import Submission.TagPath
import Submission.TagPathKeys
import Submission.TagPalette
import Submission.TagCatalogue

/-!
# Point features and ordinary interval APs

Both AP words are restrictions of pointwise functions.  Thus any lookup in the two
words, even outside the chosen prefix, is literally a colouring of the ambient interval.
-/

namespace Erdos138.IntervalFamilies

open TagFine

/-- The `m` real radix coordinates of `n`, starting with denominator `B`. -/
noncomputable def coord (m B n : ℕ) : Fin m → ℝ := fun r => Tag.radixCoord B n r

/-- The packed torus label of the point `n`. -/
noncomputable def tagAt (m B M : ℕ) (hM : 0 < M) (n : ℕ) : Palette m M :=
  pack hM (Tag.pointTag m M B n)

/-- The true (unreduced) squared-norm label of the same point. -/
abbrev normAt (m B n : ℕ) : ℤ := Tag.digitNorm m B n

/-- Packed tag word on the edge `e = (start,step)`. -/
noncomputable def w (m B M : ℕ) (hM : 0 < M) (e : ℕ × ℕ) (i : ℕ) : Palette m M :=
  tagAt m B M hM (e.1+i*e.2)

/-- Integer norm word on that very edge, at the same indices. -/
def q (m B : ℕ) (e : ℕ × ℕ) (i : ℕ) : ℤ := normAt m B (e.1+i*e.2)

/-- The pointwise definition agrees at all natural indices with the packed tag orbit
on which the frame and full-word catalogue are proved. -/
theorem w_eq_pack (m B M : ℕ) (hM : 0 < M) (e : ℕ × ℕ) :
    w m B M hM e = fun i => pack hM (Tag.tag M (coord m B e.1) (coord m B e.2) i) := by
  funext i
  exact congrArg (pack hM) (Tag.tag_eq_point i).symm

/-- The packed catalogue is independent of the radix and the edge. -/
noncomputable def catalogue (m k M : ℕ) (hM : 0 < M) : Finset (Fin k → Palette m M) :=
  packCatalogue hM (Tag.wordCatalogue m k M)

theorem mem_catalogue {m B k M : ℕ} (hM : 0 < M) (hk : 0 < k) (e : ℕ × ℕ) :
    (fun i : Fin k => w m B M hM e i.val) ∈ catalogue m k M hM := by
  rw [w_eq_pack]
  exact mem_packCatalogue hM (Tag.tag_mem_wordCatalogue hk hM (coord m B e.1) (coord m B e.2))

theorem card_catalogue_le (m k M : ℕ) (hM : 0 < M) :
    (catalogue m k M hM).card ≤ ((k+M+2)^16)^m := by
  rw [← Nat.pow_mul]
  exact (card_packCatalogue_le hM _).trans (Tag.wordCatalogue_card_le m k M)

/-- The certified path on the bounded palette, also valid for an empty or singleton prefix. -/
noncomputable def quadPathAll {m B k M : ℕ} (hM : 0 < M) (e : ℕ × ℕ)
    (hm : 0 < m) (hB : 0 < B) (hgrid : 2*k < M) (hd : 0 < e.2)
    (hfit : ∀ i < k, e.1+i*e.2 < B^m) : QuadPath k (w m B M hM e) (q m B e) (m*B^2) :=
  (Classical.choice (Tag.exists_quadPath hm hgrid hB hd hfit)).pack hM
    (fun _ _ r => Tag.pointTag_bounds hM r)

/-- Ordinary-edge interface.  For `N = B^m`, `hd` and `hfit` are exactly the two
components of `TagFine.mem_edges_fit`. -/
noncomputable def quadPath {m B k M : ℕ} (hM : 0 < M) (e : ℕ × ℕ)
    (hm : 0 < m) (hB : 0 < B) (_hk : 2 ≤ k) (hgrid : 2*k < M) (hd : 0 < e.2)
    (hfit : ∀ i < k, e.1+i*e.2 < B^m) : QuadPath k (w m B M hM e) (q m B e) (m*B^2) :=
  quadPathAll hM e hm hB hgrid hd hfit

end Erdos138.IntervalFamilies
