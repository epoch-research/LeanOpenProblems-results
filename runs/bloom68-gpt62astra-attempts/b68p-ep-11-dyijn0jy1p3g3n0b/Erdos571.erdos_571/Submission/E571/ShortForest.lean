import Submission.E571.ShortCommon
import Submission.E571.ShortCore

/-! The prepared row system supplies the tip tests of the common-tag forest.
Works for any arm length and zero or one extra black step. In particular the
one-step case specializes unchanged at `(j,k) = (3,4)`. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
namespace Erdos571.Upper.ShortCommon
open ShortPrep ShortRouting

def centerFactor (C P h : ℕ) := if h = 0 then C else factor C (P+1)
def blackFactor (C P h t N : ℕ) := forestFactor (centerFactor C P h) t N
def blackDegree (C P h t N : ℕ) := max (4*C*(P+1)+1) (forestDegree (centerFactor C P h) t N)

theorem blackFactor_pos {C : ℕ} (hC : 0 < C) (P h t N : ℕ) : 0 < blackFactor C P h t N := by
  apply forestFactor_pos; by_cases hh : h = 0 <;> simp [centerFactor,hh,hC,factor_pos hC]

private theorem filter_congr_dec {V : Type*} {p : V → Prop} {d₁ d₂ : DecidablePred p} {W : Finset V} {D C : ℕ}
    (h : D ≤ C*(@Finset.filter _ p d₁ W).card) : D ≤ C*(@Finset.filter _ p d₂ W).card :=
  Subsingleton.elim d₁ d₂ ▸ h

/-- One fixed common set of `Ω(D)` tags. All chosen black kernel positions
have length-`(r+1)+h` links to *every distinct* tag in it. This statement
spends no `row_deg`: all rows here still have their advertised degree into
the full pool, and all its points still pass every reserved tag. -/
theorem black_forest {β : ℝ} {H : HostSeq β} {i r m C L A : ℕ} {w : H.V i}
    (prep : Prepared H i r m C L A w) (h P t N : ℕ) (hh : h ≤ 1) (hc : 0 < C) (ht : 0 < t)
    (hD : 0 < H.K*H.d i) (hL : blackDegree C P h t N ≤ L) (hA : P+1 ≤ A) :
    ∃ W₀ ⊆ prep.rows, H.K*H.d i ≤ blackFactor C P h t N * W₀.card ∧ ∃ B : Finset (H.V i),
      Stars (H.G i) B t N ∧ ∀ x ∈ B, ∀ b ∈ W₀, x ≠ b → Link (H.G i) ((r+1)+h) P x b := by
  let D := H.K*H.d i
  let G := H.G i
  have hw : prep.rows.card ≤ D := (card_le_card prep.rows_sub).trans (((H.G i).card_neighborFinset_eq_degree w).le.trans (H.degHi i w))
  have hi : 4*C*(P+1)+1 ≤ L := (le_max_left ..).trans hL
  have hl : forestDegree (centerFactor C P h) t N ≤ L := (le_max_right ..).trans hL
  have high (x) (hx : x ∈ prep.J.point) := prep.point_deg x (prep.point_sub hx)
  obtain rfl | rfl : h = 0 ∨ h = 1 := by omega
  · let Q (x b : H.V i) := x ≠ b → Link G (r+1) P x b
    have deg (x) (hx : x ∈ prep.J.point) : D ≤ C*(prep.rows.filter (Q x)).card := by
      apply (high x hx).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
      intro b hb; obtain ⟨hb,he⟩ := mem_filter.mp hb
      exact mem_filter.mpr ⟨hb,fun _ => he.mono_threshold (by omega)⟩
    obtain ⟨T,hT,hs,B,_,hB,bright⟩ := star_forest Q hD hc ht hw (by simpa [centerFactor] using hl)
      (prep.J.size_sides (by omega)).2 prep.J.right (fun x hx => filter_congr_dec (p := Q x) (deg x hx))
    exact ⟨T,hT,by simpa [blackFactor,centerFactor] using hs,B,hB,bright⟩
  · have cc := factor_pos hc (P+1)
    obtain ⟨T,hT,hs,B,_,hB,bright⟩ := star_forest (fun x b => x ≠ b → Link G ((r+1)+1) P x b) hD cc ht hw
      (by simpa [centerFactor] using hl) (prep.J.size_sides (by omega)).1 prep.J.left
      (fun x hx => filter_congr_dec (p := fun b => x ≠ b → Link G ((r+1)+1) P x b)
        (neighbor_lift prep.J prep.rows hD hc hw (by omega) hA high x hx))
    exact ⟨T,hT,by simpa [blackFactor,centerFactor] using hs,B,hB,bright⟩

end Erdos571.Upper.ShortCommon
