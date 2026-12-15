import Submission.Packing

/-! # A simultaneous energy bound on finite difference packings

All layers share the same budget of off-diagonal coincidences of translates.
The shift set may be chosen independently of the horizon and of the bases.
-/

namespace Erdos39
open Finset

private def hits (s : Finset ℕ) (t : ℕ) :=
  ((s ×ˢ s) ×ˢ range t ×ˢ range t).filter fun x ↦ x.1.1 + x.2.1 = x.1.2 + x.2.2

private def off (s : Finset ℕ) (t : ℕ) :=
  (hits s t).filter fun x ↦ ¬ x.2.1 = x.2.2

private theorem local_bound {s : Finset ℕ} {N : ℕ} (h : s ⊆ range N) (t : ℕ) :
    (s.card * t)^2 ≤ (N+t) * (s.card * t + (off s t).card) := by
  have e := card_sq_le_card_mul_addEnergy s (range t) (range (N+t))
  rw [filter_eq_self.mpr (by
    rintro ⟨a,b⟩ hab
    have ha := mem_range.mp (h (mem_product.mp hab).1)
    have hb := mem_range.mp (mem_product.mp hab).2
    exact mem_range.mpr (Nat.add_lt_add ha hb)), card_product, card_range, card_range] at e
  refine e.trans (Nat.mul_le_mul_left _ ?_)
  change (hits s t).card ≤ _
  rw [← card_filter_add_card_filter_not (s := hits s t) (fun x ↦ x.2.1 = x.2.2)]
  apply Nat.add_le_add_right
  conv => rhs; rw [← card_range t, ← card_product]
  apply card_le_card_of_injOn (fun x ↦ (x.1.1,x.2.1))
  · intro x hx
    simp only [mem_coe, hits, mem_filter, mem_product] at hx ⊢
    exact ⟨hx.1.1.1.1,hx.1.1.2.1⟩
  · rintro ⟨⟨a,b⟩,i,j⟩ hx ⟨⟨c,d⟩,l,m⟩ hy he
    simp only [mem_coe, hits, mem_filter, Prod.mk.injEq] at hx hy he ⊢
    omega

/-- Every packing size profile must satisfy these simultaneous inequalities,
for every horizon `k` and every length `t` of the interval of shifts. -/
theorem FinitePacks.energy {b w : ℕ → ℕ} (h : FinitePacks b w) (k t : ℕ) :
    ∃ r : ℕ → ℕ, (∑ i ∈ range (k+1), r i) ≤ t*(t-1) ∧
      ∀ i ≤ k, (w i * t)^2 ≤ (slots b (i+1) + t) * (w i * t + r i) := by
  obtain ⟨S,hs,hu⟩ := h k
  have hh (i : ℕ) : ∃ T ⊆ S i, i ≤ k → T.card = w i := by
    by_cases hi : i ≤ k
    · obtain ⟨T,ht,he⟩ := exists_subset_card_eq (hs i hi).2
      exact ⟨T,ht,fun _ ↦ he⟩
    · exact ⟨S i,Subset.rfl,fun e ↦ (hi e).elim⟩
  choose T ht he using hh
  refine ⟨fun i ↦ (off (T i) t).card, ?_, fun i hi ↦ ?_⟩
  · rw [← card_sigma (t := fun i ↦ off (T i) t)]
    let D := ((range t) ×ˢ (range t)).filter fun p ↦ ¬ p.1 = p.2
    have hd : D.card ≤ t*(t-1) := by
      have e := card_filter_add_card_filter_not (s := range t ×ˢ range t) (fun p ↦ p.1 = p.2)
      have hdiag : t ≤ ((range t ×ˢ range t).filter fun p ↦ p.1 = p.2).card := by
        conv => lhs; rw [← card_range t]
        apply card_le_card_of_injOn (fun i ↦ (i,i))
        · exact fun i hi ↦ mem_filter.mpr ⟨mem_product.mpr ⟨hi,hi⟩,rfl⟩
        · exact fun _ _ _ _ e ↦ congrArg Prod.fst e
      rw [card_product, card_range] at e
      unfold D
      rw [Nat.mul_sub, Nat.mul_one]
      omega
    refine le_trans (card_le_card_of_injOn (fun x ↦ x.2.2) ?_ ?_) hd
    · intro x hx
      simp only [mem_coe, mem_sigma, off, hits, mem_filter, mem_product, D] at hx ⊢
      exact ⟨hx.2.1.1.2,hx.2.2⟩
    · rintro ⟨i,⟨a,c⟩,u,v⟩ hx ⟨j,⟨d,f⟩,r,s⟩ hy eq
      simp only [mem_coe, mem_sigma, off, hits, mem_filter, mem_product, mem_range,
        Nat.lt_succ_iff] at hx hy
      change (u,v) = (r,s) at eq
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rcases hu i hx.1 j hy.1 a (ht i hx.2.1.1.1.1) c (ht i hx.2.1.1.1.2)
        f (ht j hy.2.1.1.1.2) d (ht j hy.2.1.1.1.1) (by omega) with h0 | ⟨rfl,rfl,rfl⟩
      · omega
      · rfl
  · rw [← he i hi]
    exact local_bound ((ht i).trans (hs i hi).1) t

end Erdos39
