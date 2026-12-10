import Submission.RouteLabels

/-! Simple return words have degree at most two. Gluing one to a demand
word along exactly its two ends gives a cycle in the `Sol` interface. -/
namespace EG184.RouteProof
open Finset Relation

abbrev Reach (G : Edges) := ReflTransGen (fun x y : ℕ => s(x,y) ∈ G)

lemma split_word {p : List ℕ} (hp : 2 ≤ p.length) : ∃ a m b, p = a :: (m ++ [b]) := by
  cases p with
  | nil => simp at hp
  | cons a t =>
    have ht : t ≠ [] := by rintro rfl; simp at hp
    obtain ⟨m,hm⟩ := List.getLast?_eq_some_iff.mp (List.getLast?_eq_some_getLast ht)
    exact ⟨a,m,t.getLast ht,congrArg (a :: ·) hm⟩

lemma vertices_of_edge (l : List ℕ) {x y : ℕ} (he : s(x,y) ∈ pathEdges l) : x ∈ l ∧ y ∈ l := by
  induction l using List.twoStepInduction with
  | nil | singleton => simp [pathEdges] at he
  | cons_cons a b t _ ih =>
    rcases mem_insert.mp he with h|h
    · rcases Sym2.eq_iff.mp h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    · exact ⟨List.mem_cons_of_mem _ (ih b h).1,List.mem_cons_of_mem _ (ih b h).2⟩

private lemma deg_head (a : ℕ) (l : List ℕ) (hs : (a::l).Nodup) :
    deg (pathEdges (a::l)) a ≤ 1 := by
  cases l with
  | nil => simp [pathEdges,deg,nb]
  | cons b t =>
    have sub : nb (pathEdges (a::b::t)) a ⊆ {b} := by
      intro x hx
      rcases mem_insert.mp (mem_nb.mp hx) with he|he
      · exact mem_singleton.mpr (Sym2.congr_right.mp he)
      · exact ((List.nodup_cons.mp hs).1 (vertices_of_edge _ he).1).elim
    simpa only [deg,card_singleton] using card_le_card sub

lemma deg_word (l : List ℕ) (hs : l.Nodup) (x : ℕ) : deg (pathEdges l) x ≤ 2 := by
  induction l using List.twoStepInduction with
  | nil | singleton => simp [pathEdges,deg,nb]
  | cons_cons a b t _ ih =>
    by_cases ha : x = a
    · subst x; exact (deg_head _ _ hs).trans (by decide)
    have ht := (List.nodup_cons.mp hs).2
    by_cases hb : x = b
    · subst x
      have sub : nb (pathEdges (a :: b :: t)) b ⊆ insert a (nb (pathEdges (b :: t)) b) := by
        intro y hy
        rcases mem_insert.mp (mem_nb.mp hy) with h|h
        · rcases Sym2.eq_iff.mp h with ⟨he,_⟩|⟨_,he⟩
          · exact (ha he).elim
          · exact mem_insert.mpr (Or.inl he)
        · exact mem_insert_of_mem (mem_nb.mpr h)
      exact (card_le_card sub).trans ((card_insert_le ..).trans (Nat.add_le_add_right (deg_head b t ht) 1))
    · apply (card_le_card (t := nb (pathEdges (b::t)) x) ?_).trans (ih b ht)
      intro y hy
      rcases mem_insert.mp (mem_nb.mp hy) with h|h
      · rcases Sym2.eq_iff.mp h with ⟨he,_⟩|⟨he,_⟩
        · exact (ha he).elim
        · exact (hb he).elim
      · exact mem_nb.mpr h

private lemma split_edges (l : List ℕ) (b : ℕ) (r : List ℕ) :
    pathEdges (l ++ b :: r) = pathEdges (l ++ [b]) ∪ pathEdges (b :: r) := by
  induction l with
  | nil => simp [pathEdges]
  | cons x l ih =>
    cases l with
    | nil => simp [pathEdges]
    | cons y l =>
      change insert s(x,y) (pathEdges ((y::l) ++ b::r)) =
        insert s(x,y) (pathEdges ((y::l) ++ [b])) ∪ pathEdges (b::r)
      rw [ih,insert_union]

/-- Erase the connector walk and close the demand. The hypotheses on `G` say
that it can touch `I` only at the ends, and it cannot join the two ends directly. -/
lemma close_word {G : Edges} {I : Finset ℕ} {a b : ℕ} {m : List ℕ}
    (hs : (a :: (m ++ [b])).Nodup) (hI : ∀ x ∈ a :: (m ++ [b]), x ∈ I)
    (hv : ∀ x y, s(x,y) ∈ G → y ∈ I → y = a ∨ y = b) (hnd : s(b,a) ∉ G)
    (hr : Reach G b a) : ∃ H ⊆ G, (∀ x, deg H x ≤ 2) ∧ Sol (pathEdges (a :: (m ++ [b])) ∪ H) 1 := by
  obtain ⟨t,hc,hl⟩ := List.exists_isChain_cons_of_relationReflTransGen hr
  obtain ⟨u,hd,hc,he⟩ := erase_chain _ _ hc
  have hl' : (b::u).getLast? = some a := he.trans ((List.getLast?_eq_some_getLast (by simp)).trans (congrArg some hl))
  have hab : a ≠ b := fun e => (List.nodup_cons.mp hs).1 (e ▸ List.mem_concat_self)
  have hu : ∃ n, u = n ++ [a] := by
    cases u with
    | nil => exact (hab (Option.some.inj hl').symm).elim
    | cons => exact List.getLast?_eq_some_iff.mp hl'
  obtain ⟨n,rfl⟩ := hu
  have hnn : n ≠ [] := by
    rintro rfl
    exact hnd (List.isChain_cons_cons.mp hc).1
  have htail := (List.nodup_cons.mp hd).2
  have hn := List.nodup_append.mp htail
  have out (x : ℕ) (hx : x ∈ n) : x ∉ I := by
    intro hxi
    let prop (v : ℕ) := v ∈ I → v = a ∨ v = b
    have h := hc.cons_induction prop (n ++ [a]) (fun {_ _} h _ => hv _ _ h)
      (fun _ => Or.inr rfl) x (List.mem_append_left _ hx) hxi
    rcases h with rfl|rfl
    · exact hn.2.2 _ hx _ (by simp) rfl
    · exact (List.nodup_cons.mp hd).1 (List.mem_append_left _ hx)
  let p := a :: (m ++ [b])
  have simple : (p ++ n).Nodup := List.nodup_append.mpr ⟨hs,hn.1,fun x hx y hy heq => out y hy (heq ▸ hI x hx)⟩
  have len : 3 ≤ (p ++ n).length := by
    have : 0 < n.length := List.length_pos_iff.mpr hnn
    simp only [p,List.length_append,List.length_cons]; omega
  have eq : cycleEdges (p ++ n) = pathEdges p ∪ pathEdges (b :: (n ++ [a])) := by
    change pathEdges ((p ++ n) ++ [a]) = _
    simpa only [p,List.append_assoc,List.cons_append,List.nil_append] using split_edges (a::m) b (n ++ [a])
  exact ⟨_,(chain_edges _ G).mp hc,deg_word _ hd,eq ▸ Sol.cycle _ simple len⟩

end EG184.RouteProof
