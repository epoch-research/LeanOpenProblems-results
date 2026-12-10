import FormalConjecturesUtil

/-! A `B₂[G]` estimate on one pinned congruence class in a short window. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.SidonShell
open Finset

/-- A set `B` in a fixed residue class modulo `L` and a cropped interval
of diameter at most `H`, all of whose ordered two-sum fibers have size at
most `G`. There are at most `2*(H/L+1)+1` possible pair sums. -/
theorem card_sq_le (B : Finset ℕ) {L r a H G : ℕ} (hL : 0 < L)
    (hpin : ∀ x ∈ B, x % L = r) (hwin : ∀ x ∈ B, a ≤ x ∧ x ≤ a+H)
    (hG : ∀ m, #((B ×ˢ B).filter fun xy : ℕ × ℕ => xy.1+xy.2=m) ≤ G) :
    B.card^2 ≤ G*(2*(H/L+1)+1) := by
  classical
  let f (xy : ℕ × ℕ) := xy.1 / L + xy.2 / L - 2 * (a/L)
  let T := range (2*(H/L+1)+1)
  have bounds (x) (hx : x∈B) : a/L ≤ x/L ∧ x/L ≤ a/L + H/L + 1 := by
    refine ⟨Nat.div_le_div_right (hwin x hx).1,
      (Nat.div_le_div_right (hwin x hx).2).trans ?_⟩
    rw [Nat.add_div hL]; split <;> omega
  have hf : (↑(B ×ˢ B) : Set (ℕ×ℕ)).MapsTo f ↑T := by
    intro xy hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    apply mem_range.mpr
    dsimp only [f]
    have := bounds _ hx; have := bounds _ hy; omega
  have hb (z : ℕ) (_hz : z∈T) :
      #((B ×ˢ B).filter (fun xy => f xy = z)) ≤ G := by
    apply (Finset.card_le_card ?_).trans (hG (r+r+L*(z+2*(a/L))))
    intro xy hxy
    obtain ⟨hm,he⟩ := mem_filter.mp hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hm
    refine mem_filter.mpr ⟨hm,?_⟩
    have hz : z+2*(a/L)=xy.1/L+xy.2/L := by
      dsimp only [f] at he
      have := bounds _ hx; have := bounds _ hy; omega
    rw [hz, Nat.mul_add]
    have h₁ := Nat.mod_add_div xy.1 L
    have h₂ := Nat.mod_add_div xy.2 L
    rw [hpin _ hx] at h₁; rw [hpin _ hy] at h₂
    omega
  calc
    B.card^2 = (B ×ˢ B).card := by simp [sq]
    _ = ∑ z ∈ T, #((B ×ˢ B).filter (fun xy => f xy = z)) := card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _ ∈ T, G := Finset.sum_le_sum hb
    _ = _ := by simp [T,Nat.mul_comm]

end E66.SidonShell
