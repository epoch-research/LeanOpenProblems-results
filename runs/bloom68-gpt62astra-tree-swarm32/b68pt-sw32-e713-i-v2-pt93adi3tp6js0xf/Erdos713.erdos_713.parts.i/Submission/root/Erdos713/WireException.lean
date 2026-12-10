import Submission.Erdos713.WireSafe
/-! Summing all possible obstructions to an injective chain with prescribed ends. -/
open Finset SimpleGraph
namespace Erdos713.BoolNet
open scoped Classical
variable {V : Type*} [Fintype V]

private theorem bound_biUnion {ι A : Type*} [DecidableEq A] (I : Finset ι) (X : ι → Finset A)
    (c : ℕ) (hc : ∀ i ∈ I, (X i).card ≤ c) : (I.biUnion X).card ≤ I.card*c := by
  simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using (card_biUnion_le.trans (sum_le_sum hc))

abbrev WireTuple (k : ℕ) (V : Type*) := Fin (2*k+2) → V

def wireIsWalk (G : SimpleGraph V) (k : ℕ) (p : WireTuple k V) : Prop :=
  ∀ i : Fin (2*k+1), G.Adj (p i.castSucc) (p i.succ)

def wireIsTurn (G : SimpleGraph V) (k T : ℕ) (p : WireTuple k V) (j : Fin k) : Prop :=
  goodTurn G T (p ⟨2*j.val,by omega⟩) (p ⟨2*j.val+1,by omega⟩) (p ⟨2*j.val+2,by omega⟩)

def wireEnds (k : ℕ) (p : WireTuple k V) : V × V := (p 0,p (Fin.last (2*k+1)))

def wireAt (k : ℕ) (p : WireTuple k V) (i : Fin (2*k)) : V := p ⟨i.val+1,by omega⟩

noncomputable def wireWalks (G : SimpleGraph V) (k : ℕ) : Finset (WireTuple k V) :=
  univ.filter (wireIsWalk G k)

/-- Glue the elementary tuple bounds: a pair which is not routable supplies one
bounded set blocking each of its otherwise valid injective path witnesses. -/
theorem wireException (G : SimpleGraph V) (k T D : ℕ)
    (he : ∀ x y, ((wireWalks G k).filter (fun p => wireEnds k p = (x,y))).card =
      (G.adjMatrix ℕ ^ (2*k+1)) x y)
    (hr : ((wireWalks G k).filter (fun p => ¬Function.Injective p)).card ≤
      (2*k+2)^2 * Fintype.card V * D^(2*k))
    (ht : ∀ j : Fin k, ((wireWalks G k).filter (fun p => ¬wireIsTurn G k T p j)).card ≤
      (T+T^2) * (Fintype.card V)^2 * D^(2*k-1))
    (hp : ∀ (x y z : V) (i : Fin (2*k)), ((wireWalks G k).filter
      (fun p => wireEnds k p = (x,y) ∧ wireAt k p i = z)).card ≤ D^(2*k-1)) :
    (∑ x, ∑ y, (if ¬wireSafe G k T x y then 1 else 0) * (G.adjMatrix ℕ ^ (2*k+1)) x y) ≤
      ((2*k+2)^2 + k*(T+T^2) + (2*k)*T) *
        ((Fintype.card V)^2 * D^(2*k-1) + Fintype.card V * D^(2*k)) := by
  classical
  let W := wireWalks G k
  let Bad : Finset (V × V) := univ.filter (fun q => ¬wireSafe G k T q.1 q.2)
  let P := W.filter (fun p => wireEnds k p ∈ Bad)
  have hm : (∑ x, ∑ y, (if ¬wireSafe G k T x y then 1 else 0) * (G.adjMatrix ℕ ^ (2*k+1)) x y) = P.card := by
    calc
      _ = ∑ q : V × V, if ¬ wireSafe G k T q.1 q.2 then (G.adjMatrix ℕ ^ (2*k+1)) q.1 q.2 else 0 := by
        rw [Fintype.sum_prod_type]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
        split <;> simp
      _ = ∑ q ∈ Bad, (W.filter (fun p => wireEnds k p=q)).card := by
        rw [show Bad = _ from rfl, sum_filter]; apply sum_congr rfl; rintro ⟨x,y⟩ _; rw [he]
      _ = _ := sum_card_fiberwise_eq_card_filter W Bad (wireEnds k)
  let R := W.filter (fun p => ¬Function.Injective p)
  let U (j : Fin k) := W.filter (fun p => ¬wireIsTurn G k T p j)
  have hex (q : V × V) : ∃ s : Finset V, s.card ≤ T ∧ (q ∈ Bad →
      ∀ p ∈ W, wireEnds k p = q → Function.Injective p → (∀ j, wireIsTurn G k T p j) →
        ∃ i, wireAt k p i ∈ s) := by
    by_cases b : q ∈ Bad
    · have hns : ¬wireSafe G k T q.1 q.2 := (mem_filter.mp b).2
      unfold wireSafe at hns
      push Not at hns
      obtain ⟨s,hs,hn⟩ := hns
      refine ⟨s,hs,?_⟩
      intro _ p hW eq ip gt
      let e : Fin (2*k+2) ↪ V := ⟨p,ip⟩
      exact hn e (congrArg Prod.fst eq) (congrArg Prod.snd eq) (mem_filter.mp hW).2 gt
    · exact ⟨∅,by simp,fun h => (b h).elim⟩
  choose s hs hx using hex
  let Y (q : V × V) (z : V) (i : Fin (2*k)) := W.filter fun p => wireEnds k p=q ∧ wireAt k p i=z
  let Z (q : V × V) := (s q).biUnion (fun z => univ.biUnion (Y q z))
  have hZ (q) : (Z q).card ≤ T * (2*k*D^(2*k-1)) := by
    apply le_trans (bound_biUnion _ _ (2*k*D^(2*k-1)) ?_) (Nat.mul_le_mul_right _ (hs q))
    intro z _
    simpa only [card_univ,Fintype.card_fin] using
      bound_biUnion (univ : Finset (Fin (2*k))) (Y q z) (D^(2*k-1)) (fun i _ => hp q.1 q.2 z i)
  have hP : P ⊆ (R ∪ univ.biUnion U) ∪ univ.biUnion Z := by
    intro p hm
    obtain ⟨hw,hb⟩ := mem_filter.mp hm
    by_cases hI : Function.Injective p
    · by_cases hA : ∀ j, wireIsTurn G k T p j
      · obtain ⟨i,hi⟩ := hx _ hb p hw rfl hI hA
        exact mem_union_right _ (mem_biUnion.mpr ⟨_,mem_univ _, mem_biUnion.mpr
          ⟨_,hi,mem_biUnion.mpr ⟨i,mem_univ _, mem_filter.mpr ⟨hw,rfl,rfl⟩⟩⟩⟩)
      · push Not at hA
        obtain ⟨j,hj⟩ := hA
        exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨hw,hj⟩⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hw,hI⟩))
  have hU := bound_biUnion univ U _ (fun j _ => ht j)
  have hZ' := bound_biUnion univ Z _ (fun q _ => hZ q)
  rw [hm]
  calc P.card ≤ _ := card_le_card hP
       _ ≤ _ := card_union_le _ _
       _ ≤ (R.card + (univ.biUnion U).card) + (univ.biUnion Z).card := Nat.add_le_add_right (card_union_le _ _) _
       _ ≤ (_ + _) + _ := Nat.add_le_add (Nat.add_le_add hr hU) hZ'
       _ ≤ _ := by
         simp only [card_univ,Fintype.card_prod,Fintype.card_fin]
         let n := Fintype.card V
         have h : 0 ≤ (2*k+2)^2*(n^2*D^(2*k-1))+(k*(T+T^2)+2*k*T)*(n*D^(2*k)) := Nat.zero_le _
         dsimp [n] at h
         nlinarith only [h]
end Erdos713.BoolNet
