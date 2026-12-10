import Submission.PackedPath

/-! Extract a partition into simple paths from a system of contracting
uniquely matched transitions between oriented edges. -/
namespace Erdos184.PathAssembly
open SimpleGraph Function Finset Relation
open scoped Classical

variable {V E : Type*}

/-- Each cell records an orientation of its edge and a region containing all future
vertices.  Deleting the source of each cell in the next region ensures path simplicity. -/
structure System (G : SimpleGraph V) (E : Type*) where
  a : E → V
  b : E → V
  adj : ∀ e, G.Adj (a e) (b e)
  region : E → Set V
  mema : ∀ e, a e ∈ region e
  memb : ∀ e, b e ∈ region e
  step : E → E → Prop
  target : ∀ ⦃e f⦄, step e f → b e = a f
  subregion : ∀ ⦃e f⦄, step e f → region f ⊆ region e
  lost : ∀ ⦃e f⦄, step e f → a e ∉ region f
  forward : Relator.RightUnique step
  backward : Relator.LeftUnique step
  level : E → ℕ
  maxLevel : ℕ
  le_max : ∀ e, level e ≤ maxLevel
  lt_level : ∀ ⦃e f⦄, step e f → level f < level e

variable {G : SimpleGraph V} (S : System G E)

def key (e : E) := s(S.a e,S.b e)

/-- Every cell heads a simple path that traverses exactly the cells reachable from it. -/
lemma path_from (e : E) : ∃ k : E, ∃ W : G.Walk (S.a e) (S.b k),
    W.IsPath ∧ 0 < W.length ∧ (∀ x ∈ W.support, x ∈ S.region e) ∧
    W.edgeSet = key S '' {z | ReflTransGen S.step e z} ∧
    ReflTransGen S.step e k ∧ (¬∃ l, S.step k l) := by
  classical
  induction h : S.level e using Nat.strong_induction_on generalizing e with
  | h m ih =>
    by_cases hs : ∃i, S.step e i
    · obtain ⟨i,hi⟩ := hs
      obtain ⟨k,W,hp,hpos,hreg,hed,hr,hend⟩ := ih (S.level i) (h ▸ S.lt_level hi) i rfl
      have heq := S.target hi
      have ha : G.Adj (S.a e) (S.a i) := heq ▸ S.adj e
      refine ⟨k,W.cons ha,hp.cons (fun hh => S.lost hi (hreg _ hh)),by simp,?_,?_,hr.head hi,hend⟩
      · simpa only [Walk.support_cons, List.mem_cons] using (fun x (hx : x = S.a e ∨ x ∈ W.support) =>
            hx.elim (fun he => he ▸ S.mema _) (fun hh => S.subregion hi (hreg _ hh)))
      · rw [Walk.edgeSet_cons, hed, ← heq]
        change insert (key S e) _ = _
        rw [← Set.image_insert_eq]
        congr 1
        ext z
        change z = e ∨ ReflTransGen S.step i z ↔ ReflTransGen S.step e z
        constructor
        · rintro (rfl|hr)
          · rfl
          · exact hr.head hi
        · intro h
          rcases h.cases_head with rfl|⟨j,hj,hr⟩
          · exact .inl rfl
          · cases S.forward hi hj; exact .inr hr
    · refine ⟨e,(S.adj e).toWalk, ?_,by simp,?_,?_,.refl,hs⟩
      · simpa [Adj.toWalk] using (Walk.IsPath.nil (u := S.b e) (G := G)).cons (h := S.adj e) (by simpa using (S.adj e).ne)
      · intro x hx
        simp [Adj.toWalk] at hx
        rcases hx with rfl|rfl
        · exact S.mema _
        · exact S.memb _
      · have hh : {z | ReflTransGen S.step e z} = {e} := by
          ext x
          change ReflTransGen S.step e x ↔ x = e
          rw [ReflTransGen.cases_head_iff]
          exact ⟨fun hh => hh.elim Eq.symm (fun ⟨j,hj,_⟩ => False.elim (hs ⟨j,hj⟩)),fun h => Or.inl h.symm⟩
        simp [hh,key,Adj.toWalk]

def Root (e : E) : Prop := ¬ ∃ j, S.step j e
lemma root_above (e : E) : ∃ r, Root S r ∧ ReflTransGen S.step r e := by
  induction h : (S.maxLevel - S.level e) using Nat.strong_induction_on generalizing e with
  | h m ih =>
    by_cases hr : Root S e
    · exact ⟨e,hr,.refl⟩
    · obtain ⟨i,hi⟩ := Classical.not_not.mp hr
      have hi' := S.lt_level hi
      have hmax := S.le_max i
      obtain ⟨r,hr,hri⟩ := ih _ (show S.maxLevel-S.level i < m by omega) i rfl
      exact ⟨r,hr,hri.tail hi⟩

lemma root_unique {r s e : E} (hr : Root S r) (hs : Root S s)
    (hre : ReflTransGen S.step r e) (hse : ReflTransGen S.step s e) : r = s := by
  induction hre with
  | refl =>
    rcases hse.cases_tail with h|⟨i,_,hi⟩
    · exact h
    · exact False.elim (hr ⟨i,hi⟩)
  | tail pre last ih =>
    rcases hse.cases_tail with h|⟨i,hsi,hi⟩
    · exact False.elim (hs ⟨_, h ▸ last⟩)
    · cases S.backward last hi
      exact ih hsi

variable [Fintype V] [Fintype E]

lemma partition (hcover : ∀ e ∈ G.edgeSet, ∃ i, key S i = e) (hkey : Injective (key S))
    (bad : V → Finset E) (B : ℕ) (hbad : ∀ v, (bad v).card ≤ B)
    (hroot : ∀ e, Root S e → e ∈ bad (S.a e))
    (hsink : ∀ e, (¬∃ l, S.step e l) → e ∈ bad (S.b e)) :
    ∃ D : Finset (PackedPath G), Set.PairwiseDisjoint (D : Set (PackedPath G)) (fun P => P.walk.edgeSet) ∧
    (⋃ P ∈ D, P.walk.edgeSet) = G.edgeSet ∧ D.card ≤ B * Fintype.card V ∧
    ∀ v, (D.filter fun p => p.src = v ∨ p.dst = v).card ≤ B := by
  classical
  let R := {r : E // Root S r}
  choose sink W hp hpos _ hed reach ns using (fun r : R => path_from S r.1)
  let P (r : R) : PackedPath G := ⟨S.a r.1, S.b (sink r), W r, hp r, hpos r⟩
  let D := univ.image P
  have endct (v : V) : (D.filter fun p => p.src = v ∨ p.dst = v).card ≤ B := by
    let rv := univ.filter fun r : R => S.a r.1 = v ∨ S.b (sink r) = v
    let hit (r : R) := if S.a r.1 = v then r.1 else sink r
    have hit_reach (r : R) : ReflTransGen S.step r.1 (hit r) := by dsimp [hit]; split_ifs; exact .refl; exact reach r
    have hrsub : (D.filter fun p => p.src = v ∨ p.dst = v) ⊆ rv.image P := by
      intro p hm
      obtain ⟨hD,hend⟩ := mem_filter.mp hm
      obtain ⟨r,_,rfl⟩ := mem_image.mp hD
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hend⟩)
    refine (card_le_card hrsub).trans (card_image_le.trans ((card_le_card_of_injOn (t := bad v) hit ?_ ?_).trans (hbad _)))
    · intro r hr
      dsimp only [hit]
      obtain h|h := (mem_filter.mp hr).2
      · simpa [h] using h ▸ hroot r.1 r.2
      · by_cases h' : S.a r.1 = v
        · simpa [h'] using h' ▸ hroot r.1 r.2
        · simpa [h'] using h ▸ hsink (sink r) (ns r)
    · intro r _ s _ he
      apply Subtype.ext
      exact root_unique S r.2 s.2 (hit_reach r) (he ▸ hit_reach s)
  refine ⟨D,?_,?_,?_,endct⟩
  · apply Set.pairwiseDisjoint_iff.mpr
    intro p hD q hE
    obtain ⟨r,_,rfl⟩ := mem_image.mp hD
    obtain ⟨s,_,rfl⟩ := mem_image.mp hE
    rintro ⟨e,he,hf⟩
    rw [show (P r).walk.edgeSet = _ from hed r] at he
    rw [show (P s).walk.edgeSet = _ from hed s] at hf
    obtain ⟨i,hri,rfl⟩ := he
    obtain ⟨j,hsj,hji⟩ := hf
    cases hkey hji
    exact congrArg P (Subtype.ext (root_unique S r.2 s.2 hri hsj))
  · ext e
    simp only [Set.mem_iUnion, Finset.mem_image, Finset.mem_univ,true_and,D]
    refine ⟨?_,fun he => ?_⟩
    · rintro ⟨_,⟨r,rfl⟩,he⟩
      exact (P r).walk.toSubgraph.edgeSet_subset ((P r).walk.edgeSet_toSubgraph.symm ▸ he)
    · obtain ⟨i,rfl⟩ := hcover _ he
      obtain ⟨r,hr,hri⟩ := root_above S i
      let r' : R := ⟨r,hr⟩
      refine ⟨P r',⟨r',rfl⟩,?_⟩
      exact (hed r').symm ▸ Set.mem_image_of_mem (key S) hri
  · apply (Finset.card_le_mul_card_image_of_maps_to (f := PackedPath.src) (t := (Finset.univ : Finset V)) (fun _ _ => mem_univ _) B ?_).trans (by simp)
    intro v _
    apply le_trans _ (endct v)
    apply card_le_card
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1, Or.inl (mem_filter.mp hp).2⟩

end Erdos184.PathAssembly
