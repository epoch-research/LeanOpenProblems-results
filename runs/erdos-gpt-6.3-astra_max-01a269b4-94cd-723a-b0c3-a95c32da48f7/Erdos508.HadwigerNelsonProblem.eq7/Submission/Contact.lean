import Submission.Bowtie

/-! # Parity cancellation across a contact class -/

namespace Erdos508.Parity

variable {i j k l m n : Color} {α β : Type*}

/-- The regions on one side of a contact class with colors `i,j`.
These two compatibility conditions follow when the contacts have identical
near/far data relative to all other contacts with the same color pair. -/
structure Together (j : Color) (X : α → Link i) : Prop where
  see : ∀ a b k, (X b).L j k ≠ 0 → (X a).G j k
  agree : ∀ a b k, (X a).S j k = (X b).S j k

variable {X : α → Link i} {Y : β → Link j}

lemma Together.transfer (h : Together j X) (a b : α) (e : (X a).L j k ≠ 0)
    (f : (X b).L j l ≠ 0) : (X a).L j l ≠ 0 :=
  (X a).propagate (X b) e f (h.see a b l f) (h.agree a b l)

lemma Together.same (h : Together j X) (a b : α) (e : (X a).L j k ≠ 0)
    (f : (X a).L j l ≠ 0) : (X b).L j k = (X b).L j l := by
  by_cases hk : (X b).L j k = 0
  · by_contra c
    exact h.transfer b a (l := k) (k := l) (fun u => c (hk.trans u.symm)) e hk
  · exact (F.ne_zero _ hk).trans (F.ne_zero _ (h.transfer b a hk f)).symm

/-- Agreement of junction counts on both sides of the contact, and
exclusion of complementary triples, force *every* junction count to be even. -/
theorem contact_cancel [Fintype α] [Fintype β]
    (hx : Together j X) (hy : Together i Y)
    (count : ∀ r, ∑ a, (X a).L j r = ∑ b, (Y b).L i r)
    (exclude : ∀ a b {k l m n}, Six i j k l m n → (X a).S m n ≠ 0 → (Y b).L k l = 0)
    (k : Color) : ∑ a, (X a).L j k = 0 := by
  by_contra h
  obtain ⟨a, -, e⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨l,m,n,s,f,-,u,-⟩ := (X a).triangle e
  have hl : ∑ b, (Y b).L i l ≠ 0 := by
    rw [← count l, ← Finset.sum_congr (s₁ := Finset.univ) rfl
      (fun b _ => hx.same a b e f)]
    exact h
  rw [count] at h
  obtain ⟨b, -, g⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨c, -, t⟩ := Finset.exists_ne_zero_of_sum_ne_zero hl
  have E := (Y b).close_triangle (m := m) (n := n) (by grind only [Six]) g
    (hy.transfer b c g t)
  exact E (exclude a b s (by rw [u]; exact one_ne_zero))

/-- A version for the flags in a subdivision. Weights need only agree on
the regions having an odd contribution to the indicated junction count. -/
theorem weighted_cancel [Fintype α] (z w : α → F)
    (h : ∑ a, z a = 0) (hw : ∀ a b, z a ≠ 0 → z b ≠ 0 → w a = w b) :
    ∑ a, z a * w a = 0 := by
  by_cases h' : ∀ a, z a = 0
  · simp [h']
  push Not at h'
  obtain ⟨b,hb⟩ := h'
  calc
    ∑ a, z a * w a = ∑ a, z a * w b := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : z a = 0
      · simp [ha]
      rw [hw a b ha hb]
    _ = 0 := by rw [← Finset.sum_mul, h, zero_mul]

end Erdos508.Parity
