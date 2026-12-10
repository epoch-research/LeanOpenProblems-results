import Submission.NiceSlices

/-! Count long paths containing a prescribed family of slices at a prescribed position. -/

namespace E571.Nice
noncomputable section
open Finset SimpleGraph
open scoped Classical

variable {W : Type} [Fintype W]

private theorem card_clip {n Δ : ℕ} {G : SimpleGraph W} (hΔ : ∀ x, G.degree x ≤ Δ)
    (S : Finset (Seq W (n+1))) (del : Seq W (n+1) → Seq W n) (tip : Seq W (n+1) → W)
    (ret : Seq W n → W) (hadj : ∀ p ∈ S, G.Adj (ret (del p)) (tip p))
    (hext : ∀ p q, del p = del q → tip p = tip q → p = q) :
    S.card ≤ (S.image del).card * Δ := by
  classical
  calc
    _ = ∑ q ∈ S.image del, (S.filter fun p => del p = q).card :=
      card_eq_sum_card_fiberwise (fun _ hp => mem_image_of_mem _ hp)
    _ ≤ ∑ _q ∈ S.image del, Δ := by
      apply sum_le_sum; intro q _
      refine (card_le_card_of_injOn (t := G.neighborFinset (ret q)) tip ?_ ?_).trans (hΔ _)
      · intro p hp
        obtain ⟨hps,rfl⟩ := mem_filter.mp hp
        exact (G.mem_neighborFinset _ _).mpr (hadj p hps)
      · intro p hp r hr he
        exact hext p r ((mem_filter.mp hp).2.trans (mem_filter.mp hr).2.symm) he
    _ = _ := by simp

/-- Every additional edge, whether prepended or appended, costs at most `Δ` choices. -/
theorem extensions {G : SimpleGraph W} {Δ j : ℕ} (hΔ : ∀ x, G.degree x ≤ Δ)
    (H : Finset (Seq W j)) (n a : ℕ) (ha : a+j ≤ n) (S : Finset (Seq W n))
    (hp : ∀ p ∈ S, Path G p) (hc : ∀ p ∈ S, cut p a j ha ∈ H) :
    S.card ≤ H.card * Δ^(n-j) := by
  classical
  induction n generalizing a with
  | zero =>
    obtain rfl : a = 0 := by omega
    obtain rfl : j = 0 := by omega
    simpa using card_le_card (show S ⊆ H from fun p h => by simpa using hc p h)
  | succ n ih =>
    by_cases hj : j = n+1
    · subst j
      obtain rfl : a = 0 := by omega
      simpa using card_le_card (show S ⊆ H from fun p h => by simpa using hc p h)
    have hjn : j ≤ n := by omega
    rw [Nat.succ_sub hjn, pow_succ, ← Nat.mul_assoc]
    cases a with
    | zero =>
      let del (p : Seq W (n+1)) : Seq W n := fun i => p i.castSucc
      have hclip := card_clip hΔ S del (fun p => p (Fin.last (n+1))) (fun q => q (Fin.last n))
        (fun p h => (hp p h).2 (Fin.last n)) (by
          intro p q hi hl; funext t; exact Fin.lastCases hl (congrFun hi) t)
      apply hclip.trans; apply Nat.mul_le_mul_right; apply ih 0 (by omega)
      · intro q hq; obtain ⟨p,h,rfl⟩ := mem_image.mp hq
        exact ⟨(hp p h).1.comp (Fin.castSucc_injective _), fun i => (hp p h).2 i.castSucc⟩
      · intro q hq; obtain ⟨p,h,rfl⟩ := mem_image.mp hq
        exact hc p h
    | succ a =>
      let del (p : Seq W (n+1)) : Seq W n := fun i => p i.succ
      have hclip := card_clip hΔ S del (fun p => p 0) (fun q => q 0)
        (fun p h => ((hp p h).2 0).symm) (by
          intro p q ht h₀; funext t; exact Fin.cases h₀ (congrFun ht) t)
      apply hclip.trans; apply Nat.mul_le_mul_right; apply ih a (by omega)
      · intro q hq; obtain ⟨p,h,rfl⟩ := mem_image.mp hq
        exact ⟨(hp p h).1.comp (Fin.succ_injective _), fun i => (hp p h).2 i.succ⟩
      · intro q hq; obtain ⟨p,h,rfl⟩ := mem_image.mp hq
        have he : cut (del p) a j (by omega) = cut p (a+1) j ha := by
          funext t; apply congrArg p; apply Fin.ext
          change a+t.val+1 = (a+1)+t.val; omega
        rw [he]; exact hc p h

end
end E571.Nice
