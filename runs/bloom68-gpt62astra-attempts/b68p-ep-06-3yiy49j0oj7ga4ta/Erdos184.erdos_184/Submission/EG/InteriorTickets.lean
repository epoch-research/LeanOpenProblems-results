import Submission.EG.PathPartition

/-! At each hub, allocate two private choices to each of its (at most two)
incident path ends in a colour. Different paths cannot spend the same spoke. -/
namespace EG.Interior

abbrev Hits (p : List ℕ) (x : ℕ) : Prop := p.head? = some x ∨ p.getLast? = some x

structure Pairs (A : Finset (List ℕ)) (R : Finset ℕ) (t : List ℕ → Finset ℕ) : Prop where
  sub : ∀ p, t p ⊆ R
  supply : ∀ p ∈ A, 2 ≤ (t p).card
  dj : ∀ p q, p ≠ q → Disjoint (t p) (t q)

private theorem private_pairs {A : Finset (List ℕ)} {R : Finset ℕ} (ha : A.card ≤ 2)
    (hr : R.card = 4) : ∃ t, Pairs A R t := by
  classical
  have hcard : Fintype.card (A × Bool) ≤ R.card := by simp [hr]; omega
  obtain ⟨f,hf⟩ := Function.Embedding.exists_of_card_le_finset hcard
  let pair (p : A) : Finset ℕ := {f (p,true), f (p,false)}
  let t (p : List ℕ) := if h : p ∈ A then pair ⟨p,h⟩ else ∅
  have hm {p : A} {x : ℕ} : x ∈ pair p ↔ ∃ b, f (p,b) = x := by
    simp [pair, Bool.exists_bool, eq_comm, or_comm]
  refine ⟨t, ⟨?_,?_,?_⟩⟩
  · intro p; by_cases hp : p ∈ A
    · simp only [t, dif_pos hp]; intro x hx
      obtain ⟨b,rfl⟩ := hm.mp hx
      exact hf ⟨_,rfl⟩
    · simp [t,hp]
  · intro p hp; simp [t,hp,pair, f.injective.eq_iff]
  · intro p q hn
    by_cases hp : p ∈ A <;> by_cases hq : q ∈ A <;> simp only [t, hp, hq, ↓reduceDIte]
    · apply Finset.disjoint_left.mpr; intro x hx hy
      obtain ⟨b,rfl⟩ := hm.mp hx
      obtain ⟨c,he⟩ := hm.mp hy
      exact hn (congrArg (fun v : A × Bool => v.1.val) (f.injective he).symm)
    all_goals simp

theorem allocate_pairs {D : Finset (List ℕ)} {H : Finset ℕ} {r : ℕ → Finset ℕ}
    (hends : ∀ x, (D.filter fun p => Hits p x).card ≤ 2) (hr : ∀ z ∈ H, (r z).card = 4) :
    ∃ t : ℕ → List ℕ → Finset ℕ, ∀ z ∈ H, Pairs (D.filter fun p => Hits p z) (r z) (t z) := by
  classical
  have loc (z : ℕ) : ∃ t, z ∈ H → Pairs (D.filter fun p => Hits p z) (r z) t := by
    by_cases hz : z ∈ H
    · obtain ⟨t,ht⟩ := private_pairs (hends z) (hr z hz)
      exact ⟨t,fun _ => ht⟩
    · exact ⟨fun _ => ∅, fun h => (hz h).elim⟩
  choose t ht using loc
  exact ⟨t,ht⟩

end EG.Interior
