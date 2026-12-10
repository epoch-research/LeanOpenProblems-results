import Submission.E571.HeavyCount
import Submission.E571.HeavyPath

/-! Degree estimates for the family of *simple* oriented paths. -/
namespace E571.Light
open Finset SimpleGraph Function
variable {V : Type} {G : SimpleGraph V} {j : ℕ}

private def prepend (x : V) (p : PathN G j) (ha : G.Adj x p.start)
    (hf : x ∉ Set.range p.v) : PathN G (j+1) where
  v := Fin.cons (α := fun _ => V) x p.v
  inj := Fin.cons_injective_of_injective hf p.inj
  adj := by
    intro t; refine Fin.cases ?_ (fun i => ?_) t
    · simpa [PathN.start] using ha
    · change G.Adj (Fin.cons (α := fun _ => V) x p.v i.castSucc.succ) (Fin.cons (α := fun _ => V) x p.v i.succ.succ)
      simpa only [Fin.cons_succ] using p.adj i

variable [Fintype V] [DecidableRel G.Adj]

open scoped Classical in
private lemma card_le_extensions (p : PathN G j) :
    ((G.neighborFinset p.start) \ Heavy.verts p).card ≤
      ((univ : Finset (PathN G (j+1))).filter fun r => Heavy.tail r = p).card := by
  classical
  apply card_le_card_of_surjOn PathN.start
  intro x hx
  obtain ⟨ha,hn⟩ := mem_sdiff.mp hx
  have hf : x ∉ Set.range p.v := by rintro ⟨t,rfl⟩; exact hn (Heavy.mem_verts p t)
  let r := prepend x p ((G.mem_neighborFinset _ _).mp ha).symm hf
  refine ⟨r, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp [r,prepend,PathN.start]⟩
  apply PathN.ext; funext t
  change Fin.cons (α := fun _ => V) x p.v ⟨1+t.val, _⟩ = p.v t
  simpa [Fin.succ, Nat.add_comm] using Fin.cons_succ (α := fun _ => V) x p.v t

/-- At each step discard at most the already visited vertices. The normalization
`(2*K)^N` permits an integral inequality without rounding a minimum degree. -/
theorem count_paths {D K N : ℕ} (hd : ∀ x, D ≤ K * G.degree x)
    (hD : 2*K*(N+1) ≤ D) :
    Fintype.card V * D^N ≤ (2*K)^N * Fintype.card (PathN G N) := by
  classical
  suffices h : ∀ j ≤ N, Fintype.card V * D^j ≤ (2*K)^j * Fintype.card (PathN G j) from h N le_rfl
  intro j; induction j with
  | zero =>
    intro _; simp only [pow_zero, one_mul, mul_one]
    let f (x : V) : PathN G 0 := ⟨fun _ => x, fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega), fun t => t.elim0⟩
    exact Fintype.card_le_of_injective f (fun _ _ hh => congrArg PathN.start hh)
  | succ j ih =>
    intro hj
    let S := (univ : Finset (PathN G (j+1)))
    let T := (univ : Finset (PathN G j))
    have h (p : PathN G j) (_ : p ∈ T) : D ≤ (2*K)*(S.filter fun r => Heavy.tail r = p).card := by
      have hdeg : G.degree p.start ≤ (S.filter fun r => Heavy.tail r = p).card + (j+1) := by
        change (G.neighborFinset p.start).card ≤ _
        exact card_le_card_sdiff_add_card.trans (Nat.add_le_add (card_le_extensions p) (Heavy.card_verts p))
      have h1 := (hd p.start).trans (Nat.mul_le_mul_left K hdeg)
      have h2 := (Nat.mul_le_mul_left (2*K) (show j+1 ≤ N+1 by omega)).trans hD
      rw [Nat.mul_add] at h1
      nlinarith only [h1,h2]
    have he := sum_le_sum h
    rw [← mul_sum, ← card_eq_sum_card_fiberwise (f := Heavy.tail) (s := S) (t := T) (fun _ _ => mem_univ _)] at he
    simp only [S,T,sum_const,nsmul_eq_mul,card_univ] at he
    calc
      Fintype.card V * D^(j+1) = (Fintype.card V * D^j)*D := by rw [pow_succ]; ring
      _ ≤ ((2*K)^j * Fintype.card (PathN G j))*D := Nat.mul_le_mul_right _ (ih (by omega))
      _ ≤ (2*K)^j * ((2*K) * Fintype.card (PathN G (j+1))) := by simpa [mul_assoc] using Nat.mul_le_mul_left ((2*K)^j) he
      _ = _ := by rw [pow_succ]; ring

open scoped Classical in
private lemma start_bound {D : ℕ} (hd : ∀ x, G.degree x ≤ D) (x : V) (l : ℕ) :
    ((univ : Finset (PathN G l)).filter fun p => p.start = x).card ≤ D^l := by
  classical
  exact (Heavy.paths_le_ways univ _ x (fun _ h => (mem_filter.mp h).2) (fun _ _ => mem_univ _)).trans
    (Heavy.ways_le hd _ _ _)

open scoped Classical in
private lemma finish_bound {D : ℕ} (hd : ∀ x, G.degree x ≤ D) (x : V) (l : ℕ) :
    ((univ : Finset (PathN G l)).filter fun p => p.finish = x).card ≤ D^l := by
  classical
  refine le_trans (card_le_card_of_injOn (Heavy.backwards (G := G) (n := l)) ?_ ?_) (start_bound hd x l)
  · intro p hp; exact mem_filter.mpr ⟨mem_univ _,by simpa [Heavy.backwards,PathN.start,PathN.finish] using (mem_filter.mp hp).2⟩
  · intro p _ q _ h; apply PathN.ext; funext t
    simpa [Heavy.backwards] using congrArg (fun r : PathN G l => r.v t.rev) h

/-- When a contiguous piece is pinned, only one neighbor choice per edge
outside that piece remains. -/
lemma count_extensions {N s i D : ℕ} (hs : s+i ≤ N) (hd : ∀ x, G.degree x ≤ D)
    (A : Finset (PathN G i)) (T : Finset (PathN G N))
    (ht : ∀ p ∈ T, p.sub s i hs ∈ A) : T.card ≤ D^(N-i) * A.card := by
  classical
  apply card_le_mul_card_image_of_maps_to ht
  intro q _
  let L := (univ : Finset (PathN G s)).filter fun p => p.finish = q.start
  let R := (univ : Finset (PathN G (N-(s+i)))).filter fun p => p.start = q.finish
  let out (p : PathN G N) := (p.sub 0 s (by omega), p.sub (s+i) (N-(s+i)) (by omega))
  have he : (T.filter fun p => p.sub s i hs = q).card ≤ (L ×ˢ R).card := by
    apply card_le_card_of_injOn out
    · intro p hp
      have eq := (mem_filter.mp hp).2
      apply mem_product.mpr; constructor
      · exact mem_filter.mpr ⟨mem_univ _,by simpa [out,PathN.start,PathN.finish,PathN.sub] using congrArg PathN.start eq⟩
      · exact mem_filter.mpr ⟨mem_univ _,by simpa [out,PathN.start,PathN.finish,PathN.sub] using congrArg PathN.finish eq⟩
    · intro p hp p' hp' eq
      apply PathN.ext; funext t
      by_cases h1 : t.val ≤ s
      · simpa [out,PathN.sub] using congrArg (fun z : PathN G s × PathN G (N-(s+i)) => z.1.v ⟨t.val, by omega⟩) eq
      by_cases h2 : t.val ≤ s+i
      · have em := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
        simpa [PathN.sub,Nat.add_sub_of_le (by omega : s ≤ t.val)] using congrArg (fun z : PathN G i => z.v ⟨t.val-s, by omega⟩) em
      · simpa [out,PathN.sub,Nat.add_sub_of_le (by omega : s+i ≤ t.val)] using congrArg (fun z : PathN G s × PathN G (N-(s+i)) => z.2.v ⟨t.val-(s+i), by omega⟩) eq
  rw [card_product] at he
  refine he.trans ((Nat.mul_le_mul (finish_bound hd _ _) (start_bound hd _ _)).trans ?_)
  rw [← pow_add, show s+(N-(s+i)) = N-i by omega]

end E571.Light
