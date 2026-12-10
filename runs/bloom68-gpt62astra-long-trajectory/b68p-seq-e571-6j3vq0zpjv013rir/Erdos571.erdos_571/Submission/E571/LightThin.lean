import Submission.E571.LightSelect
import Submission.E571.LightGreedy

/-! Multiplicities in a fixed window and thinning with private connector interiors. -/
namespace E571.Light
open Finset SimpleGraph Function
variable {V : Type} {G : SimpleGraph V} {k : ℕ}

abbrev connector (p : PathN G (k+2)) : PathN G k := p.sub 1 k (by omega)
abbrev oldPair (p : PathN G (k+2)) := ((connector p).start,(connector p).finish)

lemma adj_left (p : PathN G (k+2)) : G.Adj p.start (connector p).start := p.adj 0
lemma adj_right (p : PathN G (k+2)) : G.Adj p.finish (connector p).finish := by
  simpa [connector, PathN.sub, PathN.finish, Fin.last, show 1+k = k+1 from Nat.add_comm .. ] using (p.adj ⟨k+1,by omega⟩).symm

variable [Fintype V] {f : ℕ → ℕ} (w : Window G f k)

lemma role_left {p : PathN G (k+2)} (hp : p ∈ w.paths) : (w.role (connector p).start).val = 1 :=
  congrArg Fin.val (w.labels p hp ⟨1,by omega⟩)
lemma role_right {p : PathN G (k+2)} (hp : p ∈ w.paths) : (w.role (connector p).finish).val = k+1 := by
  simpa [connector,PathN.sub,PathN.finish, Nat.add_comm] using congrArg Fin.val (w.labels p hp ⟨k+1,by omega⟩)
lemma role_middle {p : PathN G (k+2)} (hp : p ∈ w.paths) (j : Fin (k-1)) :
    (w.role ((connector p).middle j)).val = j.val+2 := by
  simpa [connector,PathN.sub, PathN.middle, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using
    congrArg Fin.val (w.labels p hp ⟨j.val+2,by have := j.isLt; omega⟩)

private lemma connector_inj : Set.InjOn (connector (G := G) (k := k)) w.paths := by
  intro p hp q hq he; apply PathN.ext; funext t
  by_cases h0 : t.val = 0
  · rw [show t = 0 from Fin.ext h0]; exact (w.ends p hp).1.trans (w.ends q hq).1.symm
  by_cases hN : t.val = k+2
  · rw [show t = Fin.last _ from Fin.ext hN]; exact (w.ends p hp).2.trans (w.ends q hq).2.symm
  · have h1 : 1 + (t.val-1) = t.val := by omega
    simpa [connector,PathN.sub,h1] using congrArg (fun r : PathN G k => r.v ⟨t.val-1,by have := t.isLt; omega⟩) he

open scoped Classical in
lemma pair_load (hk : 1 ≤ k) (u : V × V) : (w.paths.filter fun p => oldPair p = u).card ≤ f k := by
  classical
  refine le_trans (card_le_card_of_injOn connector ?_ ?_) (good_fiber G f k u.1 u.2)
  · intro p hp; obtain ⟨hm,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨w.clean p hm k 1 (by omega) hk le_rfl, congrArg Prod.fst he, congrArg Prod.snd he⟩
  · exact (connector_inj w).mono (filter_subset _ _)

open scoped Classical in
private lemma position_load (hf : Monotone f) (j : Fin (k-1)) (z : V) :
    (w.paths.filter fun p => (connector p).middle j = z).card ≤ f k * f k := by
  classical
  let N := k+2
  let a := j.val+2
  have ha : 2 ≤ a ∧ a ≤ k := by have := j.isLt; dsimp [a]; omega
  let L := PathN.fiber (good G f a) w.x z
  let R := PathN.fiber (good G f (N-a)) z w.y
  let T := w.paths.filter fun p => (connector p).middle j = z
  have he : T.card ≤ (L ×ˢ R).card := by
    apply card_le_card_of_injOn (fun p : PathN G N => (p.sub 0 a (by dsimp [N]; omega),p.sub a (N-a) (by dsimp [N]; omega))) _
      (Heavy.cut_inj (by dsimp [N]; omega : a ≤ N)).injOn
    intro p hp; obtain ⟨hm,hz⟩ := mem_filter.mp (show p ∈ T from hp)
    have hpos : p.v ⟨a,by dsimp [N]; omega⟩ = z := by
      simpa [a,PathN.middle,connector,PathN.sub,Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hz
    apply mem_product.mpr; constructor
    · apply mem_filter.mpr; exact ⟨w.clean p hm a 0 (by omega) (by omega) ha.2,
        (w.ends p hm).1,by simpa [PathN.finish,PathN.sub] using hpos⟩
    · apply mem_filter.mpr; refine ⟨w.clean p hm (N-a) a (by dsimp [N]; omega) (by dsimp [N]; omega) (by dsimp [N]; omega), ?_, ?_⟩
      · simpa [PathN.start,PathN.sub] using hpos
      · simpa [PathN.finish,PathN.sub,Fin.last,Nat.add_sub_of_le (by dsimp [N]; omega : a ≤ N),N] using (w.ends p hm).2
  rw [card_product] at he
  exact he.trans (Nat.mul_le_mul ((good_fiber G f a _ _).trans (hf ha.2))
    ((good_fiber G f (N-a) _ _).trans (hf (by dsimp [N]; omega))))

open scoped Classical in
/-- A vertex lies in at most `f k * f k` connector interiors in the *whole*
window, not just among paths emanating from one old vertex. -/
theorem middle_load (hf : Monotone f) (z : V) :
    (w.paths.filter fun p => ∃ j, (connector p).middle j = z).card ≤ f k * f k := by
  classical
  let T := w.paths.filter fun p => ∃ j, (connector p).middle j = z
  by_cases hn : T.Nonempty
  · obtain ⟨p,hp⟩ := hn
    obtain ⟨hm,j,hj⟩ := mem_filter.mp hp
    have hz := role_middle w hm j
    rw [hj] at hz
    refine (card_le_card ?_).trans (position_load w hf j z)
    intro q hq; obtain ⟨hm',i,hi⟩ := mem_filter.mp hq
    have hv := role_middle w hm' i; rw [hi] at hv
    obtain rfl : i = j := Fin.ext (by omega)
    exact mem_filter.mpr ⟨hm',hi⟩
  · change T.card ≤ _; simp [not_nonempty_iff_eq_empty.mp hn]

/-- One representative per pair, with globally disjoint interiors. -/
structure Private (T : Finset (PathN G (k+2))) : Prop where
  pairs : Set.InjOn (oldPair (G := G) (k := k)) (T : Set _)
  interiors : ∀ p ∈ T, ∀ q ∈ T, ∀ j t, (connector p).middle j = (connector q).middle t → p = q

def thinCost (k F : ℕ) := F + (k-1)*(F*F)

theorem thin_window (hk : 1 ≤ k) (hf : Monotone f) :
    ∃ T ⊆ w.paths, Private T ∧ w.paths.card ≤ thinCost k (f k) * T.card := by
  classical
  let conflict (p q : PathN G (k+2)) := oldPair p = oldPair q ∨ ∃ j t, (connector p).middle j = (connector q).middle t
  have bound (p : PathN G (k+2)) (_ : p ∈ w.paths) : (w.paths.filter (conflict p)).card ≤ thinCost k (f k) := by
    let A := w.paths.filter fun q => oldPair q = oldPair p
    let B (j : Fin (k-1)) := w.paths.filter fun q => ∃ t, (connector q).middle t = (connector p).middle j
    have hsub : w.paths.filter (conflict p) ⊆ A ∪ univ.biUnion B := by
      intro q hq; obtain ⟨hm,he|⟨j,t,he⟩⟩ := mem_filter.mp hq
      · exact mem_union_left _ (mem_filter.mpr ⟨hm,he.symm⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hm,t,he.symm⟩⟩)
    refine ((card_le_card hsub).trans (card_union_le ..)).trans (Nat.add_le_add (pair_load w hk _) (card_biUnion_le.trans ?_))
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using
      sum_le_sum (fun j (_ : j ∈ (univ : Finset (Fin (k-1)))) => middle_load w hf ((connector p).middle j))
  obtain ⟨T,ht,hpair,hc⟩ := thin conflict (fun _ => Or.inl rfl) (by
    rintro p q (h|⟨j,t,h⟩); exact Or.inl h.symm; exact Or.inr ⟨t,j,h.symm⟩) w.paths (thinCost k (f k)) bound
  refine ⟨T,ht,⟨?_,?_⟩,hc⟩
  · intro p hp q hq h; by_contra hn; exact hpair hp hq hn (Or.inl h)
  · intro p hp q hq j t h; by_contra hn; exact hpair hp hq hn (Or.inr ⟨j,t,h⟩)

end E571.Light
