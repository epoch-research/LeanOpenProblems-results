import Submission.E713.LinkCounting

/-! # A directed rectangle of pivots

Take a fixed-size sample of high-degree rows. If all populous traces on this
sample had size less than seven, the sample would have too few incidences.
There are only a constant number of traces. Irreflexivity separates the two
sets of labels; we do not symmetrize the link relation.
-/
namespace E713.Pack.Link
open SimpleGraph Finset Gadget
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem two_caps {α : Type*} (S : Finset α) (P : α → Prop) [DecidablePred P] (f : α → ℕ) {a b : ℕ}
    (low : ∀ x ∈ S, ¬ P x → f x ≤ a) (cap : ∀ x ∈ S, f x ≤ b) :
    (∑ x ∈ S, f x) ≤ S.card*a + (S.filter P).card*b := by
  classical
  have pt (x) (hx : x ∈ S) : f x ≤ a + if P x then b else 0 := by
    split_ifs with h
    · exact (cap x hx).trans (Nat.le_add_left ..)
    · simpa using low x hx h
  have h := sum_le_sum pt
  rw [sum_add_distrib,← sum_filter P (fun _ => b)] at h
  simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using h

/-- A fixed number of high-degree rows, sufficient also to force a trace of
size seven on them. -/
private def sampleSize (D : ℕ) := 16*(D+1)

def rectangleScale (D : ℕ) :=
  let m := sampleSize D
  1 + 2*D*m + 2*D*(9*2^m*m)

theorem pivot_rectangle {R D : ℕ} (large : rectangleScale D ≤ R) (hD : 0 < D)
    (size : Fintype.card V ≤ R^2) (mass : R^4 ≤ D*(links G).card) :
    ∃ pivot : Role ↪ V, ∀ l r, Linked G (pivot (.inl l)) (pivot (.inr r)) := by
  classical
  let m := sampleSize D
  have big : 1 + 2*D*m + 2*D*(9*2^m*m) ≤ R := large
  have pos : 0 < R := by omega
  have rr : R ≤ R^2 := by simpa only [sq,one_mul] using Nat.mul_le_mul_right R (show 1 ≤ R from pos)
  let N (u : V) := univ.filter (Linked G u)
  have tot : (links G).card = ∑ u, (N u).card := by
    simpa only [links,univ_product_univ,N] using count_product (univ : Finset V) univ (Linked G)
  let high := univ.filter fun u => R^2 ≤ 2*D*(N u).card
  have sm : 2*D*(links G).card ≤ Fintype.card V*R^2 + high.card*(2*D*R^2) := by
    rw [tot,mul_sum]
    simpa only [card_univ] using two_caps (univ : Finset V) (fun u => R^2 ≤ 2*D*(N u).card)
      (fun u => 2*D*(N u).card) (fun _ _ hn => le_of_not_ge hn)
      (fun u _ => Nat.mul_le_mul_left _ ((card_le_univ (N u)).trans size))
  have ch : R^2 ≤ 2*D*high.card := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pos 2)
    nlinarith only [sm,Nat.mul_le_mul_right (R^2) size,mass]
  have plenty : m ≤ high.card := Nat.le_of_mul_le_mul_left (by omega : 2*D*m ≤ 2*D*high.card) (by positivity)
  obtain ⟨S,sub,cS⟩ := exists_subset_card_eq plenty
  let trace (y : V) := S.filter fun u => Linked G u y
  have flip : (∑ u ∈ S, (N u).card) = ∑ y, (trace y).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
  have lo : m*R^2 ≤ 2*D*∑ y, (trace y).card := by
    simpa only [sum_const,nsmul_eq_mul,Nat.cast_id,← mul_sum,cS,flip] using
      sum_le_sum (s := S) fun u hu => (mem_filter.mp (sub hu)).2
  let rich := univ.filter fun y => 7 ≤ (trace y).card
  have hi : (∑ y, (trace y).card) ≤ Fintype.card V*7 + rich.card*m := by
    simpa only [card_univ] using two_caps univ (fun y => 7 ≤ (trace y).card) (fun y => (trace y).card)
      (fun _ _ hn => le_of_not_ge hn) (fun _ _ => (card_filter_le ..).trans_eq cS)
  have exists_trace : ∃ t ∈ S.powerset, 9 ≤ (rich.filter fun y => trace y = t).card := by
    by_contra! hn
    have cap : rich.card ≤ 9*2^m := by
      rw [← cS,← card_powerset]
      exact card_le_mul_card_image_of_maps_to (f := trace) (fun _ _ => mem_powerset.mpr (filter_subset ..)) _
        (fun t ht => (hn t ht).le)
    have up : (∑ y, (trace y).card) ≤ R^2*7 + 9*2^m*m :=
      hi.trans (Nat.add_le_add (Nat.mul_le_mul_right _ size) (Nat.mul_le_mul_right _ cap))
    have err : 2*D*(9*2^m*m) ≤ R^2 := by omega
    change (16*(D+1))*R^2 ≤ _ at lo
    nlinarith only [lo,Nat.mul_le_mul_left (2*D) up,err,pow_pos pos 2,Nat.zero_le (D*R^2)]
  obtain ⟨t,_,ht⟩ := exists_trace
  let F := rich.filter fun y => trace y = t
  obtain ⟨g,hg⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 9) (s := F) (by simpa using ht)
  have hy (r) : g r ∈ F := hg ⟨r,rfl⟩
  have c : 7 ≤ t.card := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp (hy 0)
    exact h₂ ▸ (mem_filter.mp h₁).2
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset (α := Fin 7) (by simpa using c)
  have all (l r) : Linked G (f l) (g r) := by
    have h : f l ∈ t := hf ⟨l,rfl⟩
    rw [← (mem_filter.mp (hy r)).2] at h; exact (mem_filter.mp h).2
  refine ⟨⟨Sum.elim f g,?_⟩,all⟩
  rintro (l|r) (l'|r') he
  · exact congrArg Sum.inl (f.injective he)
  · exact ((all l r').1 he).elim
  · exact ((all l' r).1 he.symm).elim
  · exact congrArg Sum.inr (g.injective he)

end E713.Pack.Link
