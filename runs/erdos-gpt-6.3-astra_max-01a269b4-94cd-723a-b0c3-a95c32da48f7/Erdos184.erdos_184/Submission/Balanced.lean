import Submission.Rotation
import Submission.Transfer

/-!
## Balanced path decomposition

Start with a trivial path at each vertex. Add cycles by transferring one end
along each edge in order around the cycle, so in the end every vertex still
has exactly two ends. We can stop with a forest, hence at most `n` spare edges.
-/
namespace EG
open Finset
variable {V : Type*} [DecidableEq V] {A U : Finset V} {E G P : ES V}
  {k : ℕ} {t : V → ℕ} {a b : V}

/-- Send a spare endpoint along a path. -/
lemma Strings.send (p : Strings E k t) (ht : ∀ z ∈ U, 0 < t z) (ha : 2 ≤ t a)
    (l : Line a b A P) (d : Disjoint P E) (g : On (P ∪ E) U) :
    ∃ t', Strings (P ∪ E) k t' ∧ (∀ z ∈ U, 0 < t' z) ∧ 2 ≤ t' b ∧ t' + pt a = t + pt b := by
  induction l generalizing E t with
  | nil => exact ⟨t, by rwa [empty_union], ht, ha, rfl⟩
  | @cons a x b A P h l ih =>
    have no := disjoint_insert_left.mp d
    have sub : insert s(x,a) E ⊆ insert s(a,x) P ∪ E :=
      insert_subset (mem_union_left _ (flip (mem_insert_self ..))) subset_union_right
    obtain ⟨s,q,he⟩ := p.transfer ht (g.sub sub) (fun e => no.1 (flip e))
    have pos : ∀ z ∈ U, 0 < s z := by
      intro z hz
      have hz' := ht z hz
      have eq := congrFun he z
      by_cases e : z = a
      · subst z; simp only [Pi.add_apply,pt_self] at eq; omega
      · simp only [Pi.add_apply,pt_ne e] at eq; omega
    have hx := g (mem_union_left E (mem_insert_self s(a,x) P))
    have sx : 2 ≤ s x := by
      have eq := congrFun he x
      simp only [Pi.add_apply, pt_ne hx.2.2.symm, pt_self] at eq
      have := ht x hx.2.1; omega
    have tot : P ∪ insert s(x,a) E = insert s(a,x) P ∪ E := by
      rw [Sym2.eq_swap, union_insert, insert_union]
    obtain ⟨t',r,hr,hb,ht'⟩ := ih q pos sx
      (disjoint_insert_right.mpr ⟨l.on.notMem' h,no.2⟩) (by rw [tot]; exact g)
    rw [tot] at r
    refine ⟨t',r,hr,hb,?_⟩
    funext z
    have eq₁ := congrFun he z
    have eq₂ := congrFun ht' z
    simp only [Pi.add_apply] at eq₁ eq₂ ⊢
    omega

lemma Strings.cycle (p : Strings E k t) (ht : ∀ z ∈ U, t z = 2)
    (c : Circuit A P) (d : Disjoint P E) (g : On (P ∪ E) U) : Strings (P ∪ E) k t := by
  cases c with
  | @close a b P l h =>
    obtain ⟨he,hd⟩ := disjoint_insert_left.mp d
    rw [insert_union] at g ⊢
    have ha : 2 ≤ t a := (ht a (g.left (mem_insert_self ..))).symm.le
    obtain ⟨s,q,hs,hb,eq⟩ := p.send (fun z hz => by rw [ht z hz]; decide) ha l hd
      (g.sub (subset_insert ..))
    obtain ⟨t',r,eq'⟩ := q.transfer hs g (fun he' => (mem_union.mp he').elim (l.outside h) he)
    suffices t' = t by rwa [← this]
    funext z
    have eq₁ := congrFun eq z
    have eq₂ := congrFun eq' z
    simp only [Pi.add_apply] at eq₁ eq₂
    omega

lemma trivial_strings (U : Finset V) : ∃ t : V → ℕ, Strings ∅ U.card t ∧
    ∀ x, t x = if x ∈ U then 2 else 0 := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0, .empty, by simp⟩
  | @insert a U ha ih =>
    obtain ⟨t,p,ht⟩ := ih
    refine ⟨t + (pt a + pt a), ?_, ?_⟩
    · rw [card_insert_of_notMem ha]
      simpa using p.add (.path (.nil a)) (by simp)
    · intro x
      by_cases hx : x = a
      · subst x; simp [ht,ha]
      · simp [ht,pt_ne hx,hx]

lemma extend_strings {F : ES V} (g : On G U) (p : Strings F k t) (sub : F ⊆ G)
    (ht : ∀ x ∈ U, t x = 2) :
    ∃ E ⊆ G, Strings E k t ∧ (G \ E).card ≤ U.card := by
  by_cases h : (G \ F).card ≤ U.card
  · exact ⟨_,sub,p,h⟩
  obtain ⟨A,C,c,hc,_⟩ := long_cycle (g.sub (show G \ F ⊆ G from sdiff_subset))
    (k := 1) le_rfl (by rwa [Nat.mul_one, ← not_le])
  have ss : C ∪ F ⊆ G := union_subset (hc.trans sdiff_subset) sub
  have d : Disjoint C F := disjoint_sdiff_self_left.mono_left hc
  exact extend_strings g (p.cycle ht c d (g.sub ss)) ss ht
termination_by (G \ F).card
decreasing_by
  apply card_lt_card
  refine (ssubset_iff_of_subset (sdiff_subset_sdiff Subset.rfl subset_union_right)).mpr ?_
  have hpos : 0 < C.card := by rw [c.card]; have := c.size; omega
  obtain ⟨e,he⟩ := card_pos.mp hpos
  exact ⟨e,hc he,fun em => (mem_sdiff.mp em).2 (mem_union_left _ he)⟩

/-- At most `n` paths, at most two endpoints at any vertex, at most `n`
remaining edges. Trivial paths are counted. -/
theorem balanced (g : On G U) :
    ∃ E ⊆ G, ∃ t, Strings E U.card t ∧ (∀ x ∈ U, t x = 2) ∧ (G \ E).card ≤ U.card := by
  obtain ⟨t,p,ht⟩ := trivial_strings U
  have h : ∀ x ∈ U, t x = 2 := fun x hx => by simp [ht,hx]
  obtain ⟨E,s,q,r⟩ := extend_strings g p (empty_subset _) h
  exact ⟨E,s,t,q,h,r⟩
end EG
