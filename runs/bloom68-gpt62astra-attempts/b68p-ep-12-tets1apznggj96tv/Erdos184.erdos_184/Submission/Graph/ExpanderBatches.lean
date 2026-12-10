import Submission.Graph.ExpanderTrim
import Submission.Graph.PathPartition
import Submission.Graph.Separator

/-! # Localizing paths away from a return bank

The complements of three disjoint banks form an edge cover of the complete
host: every edge misses at least one of the three banks. Assign it to the
first available complement, then partition each of the three edge sets into
paths. Keep the bank label even after the lists have been concatenated.
-/

namespace CyclePartition.Expander

open Finset Routes

def Wire.Ready (Q : Vertices) (W : Finset Vertices) (D : ℝ) (p : Wire) : Prop :=
  Hits W p.bank D ∧ p.verts.Nodup ∧ ∀ v ∈ p.verts, v ∈ Q \ p.bank

def Segment.Ready (Q : Vertices) (W : Finset Vertices) (D : ℝ) (p : Segment) : Prop :=
  Hits W p.bank D ∧ p.verts.Nodup ∧ ∀ v ∈ p.verts, v ∈ Q \ p.bank

theorem Wire.Ready.trim {Q W D p} (h : Wire.Ready Q W D p) (H J : Vertices) :
    (p.trim H J).Ready Q W D := by
  obtain ⟨hh,hn,hs⟩ := h
  rw [p.ends H J] at hn hs
  exact ⟨hh, hn.of_append_right.of_append_left, fun v hv => hs v
    (List.mem_append_right _ (List.mem_append_left _ hv))⟩

private theorem path_inside {S : Vertices} (a b : ℕ) (t : List ℕ)
    (h : On S (pathEdges (a :: b :: t))) : ∀ v ∈ a :: b :: t, v ∈ S := by
  have he : s(a,b) ∈ pathEdges (a :: b :: t) := by simp [pathEdges]
  have hh := h he
  induction t generalizing a b with
  | nil => simpa using hh.2
  | cons c t ih =>
    have ht : On S (pathEdges (b :: c :: t)) := by
      intro x y hxy
      have h' : s(x,y) ∈ insert s(a,b) (pathEdges (b :: c :: t)) := mem_insert_of_mem hxy
      exact h (by simpa only [pathEdges, links_cons_cons, List.toFinset_cons] using h')
    exact List.forall_mem_cons.mpr ⟨hh.2.1, ih b c ht (by simp [pathEdges]) (ht (by simp [pathEdges]))⟩

private theorem expose (B : Vertices) (l : List ℕ) : (pathEdges l).card ≤ 2 ∨
    ∃ p : Wire, p.bank = B ∧ p.verts = l := by
  cases l with
  | nil => simp [pathEdges]
  | cons a l =>
    cases l with
    | nil => simp [pathEdges]
    | cons b t =>
      obtain rfl | ⟨u,d,rfl⟩ := List.eq_nil_or_concat' t
      · simp [pathEdges]
      obtain rfl | ⟨m,c,rfl⟩ := List.eq_nil_or_concat' u
      · exact Or.inl (by simpa [pathEdges] using (card_le_two (a := s(a,b)) (b := s(b,d))))
      · exact Or.inr ⟨⟨B,a,b,m,c,d⟩, rfl, by simp [Wire.verts, List.append_assoc]⟩

private theorem disjoint_gather {α : Type*} {f : α → Edges} {E : Edges} {l : List α}
    (hd : ∀ p ∈ l, Disjoint E (f p)) : Disjoint E (gather f l) := by
  refine disjoint_left.mpr fun {e} he hm => ?_
  obtain ⟨p,hp,h⟩ := mem_gather.mp hm
  exact disjoint_left.mp (hd p hp) he h

private theorem extract_wires {Q B : Vertices} {W : Finset Vertices} {D : ℝ}
    (hh : Hits W B D) (ls : List (List ℕ))
    (hg : ∀ l ∈ ls, l.Nodup ∧ ∀ v ∈ l, v ∈ Q \ B)
    (hd : ls.Pairwise fun p q => Disjoint (pathEdges p) (pathEdges q)) :
    ∃ ws, Cover Wire.edges (gather pathEdges ls) ws (2*ls.length) ∧
      (∀ w ∈ ws, Wire.Ready Q W D w) ∧ ws.length ≤ ls.length := by
  induction ls with
  | nil => exact ⟨[], Cover.empty _ _ (by simp), by simp, by simp⟩
  | cons l ls ih =>
    obtain ⟨hf,ht⟩ := List.pairwise_cons.mp hd
    obtain ⟨ws,hws,hready,hlen⟩ := ih (fun p hp => hg p (.tail _ hp)) ht
    have head : ∃ us, Cover Wire.edges (pathEdges l) us 2 ∧
        (∀ w ∈ us, Wire.Ready Q W D w) ∧ us.length ≤ 1 := by
      obtain h | ⟨w,hb,he⟩ := expose B l
      · exact ⟨[], Cover.empty _ _ h, by simp, by simp⟩
      · have hgood := hg l (.head _)
        refine ⟨[w], he ▸ (Cover.one Wire.edges w).mono (by decide), ?_, by simp⟩
        simpa only [List.forall_mem_singleton, Wire.Ready, he, hb] using And.intro hh hgood
    obtain ⟨us,hus,hgu,hlu⟩ := head
    refine ⟨us ++ ws, (hus.append hws (disjoint_gather hf)).mono (by simp; omega),
      fun w hw => (List.mem_append.mp hw).elim (hgu w) (hready w), ?_⟩
    simp; omega

private theorem one_bank {Q B : Vertices} {W : Finset Vertices} {D : ℝ} {E : Edges}
    (hon : On (Q \ B) E) (hh : Hits W B D) :
    ∃ ws, Cover Wire.edges E ws (4*Q.card) ∧ (∀ w ∈ ws, Wire.Ready Q W D w) ∧
      ws.length ≤ 2*Q.card := by
  obtain ⟨ls,hsp,hpath,hlen⟩ := path_partition (Q \ B) E hon
  have hins (l) (hl : l ∈ ls) : ∀ v ∈ l, v ∈ Q \ B := by
    have hlen := (hpath l hl).2
    obtain _ | ⟨a,_ | ⟨b,t⟩⟩ := l
    · simp at hlen
    · simp at hlen
    apply path_inside
    exact fun _ _ hxy => hon ((hsp.2 _).mpr ⟨_,List.mem_map_of_mem hl,hxy⟩)
  obtain ⟨ws,hws,hg,hl⟩ := extract_wires hh ls (fun l hl => ⟨(hpath l hl).1, hins l hl⟩)
    (List.pairwise_map.mp hsp.1)
  rw [gather_of_splits hsp] at hws
  have hle := card_le_card (sdiff_subset : Q \ B ⊆ Q)
  exact ⟨ws,hws.mono (by omega),hg,by omega⟩

private theorem all_banks {Q : Vertices} {W : Finset Vertices} {D : ℝ}
    {bs : List Vertices} {fs : List Edges}
    (h : List.Forall₂ (fun B F => On (Q \ B) F) bs fs) (hd : fs.Pairwise Disjoint)
    (hh : ∀ B ∈ bs, Hits W B D) : ∃ ws,
      Cover Wire.edges (gather id fs) ws (4*Q.card*bs.length) ∧
      (∀ w ∈ ws, Wire.Ready Q W D w) ∧ ws.length ≤ 2*Q.card*bs.length := by
  induction h with
  | nil => exact ⟨[], Cover.empty _ _ (by simp), by simp, by simp⟩
  | @cons B E bs fs hon _ ih =>
    obtain ⟨hf,ht⟩ := List.pairwise_cons.mp hd
    obtain ⟨ws,hws,hg,hl⟩ := ih ht (fun b hb => hh b (.tail _ hb))
    obtain ⟨us,hus,hgu,hu⟩ := one_bank hon (hh B (.head _))
    have hdis : Disjoint E (gather id fs) := disjoint_gather hf
    refine ⟨us ++ ws, (hus.append hws hdis).mono ?_,
      fun w hw => (List.mem_append.mp hw).elim (hgu w) (hg w), ?_⟩
    · simp only [List.length_cons, Nat.mul_succ]; omega
    · simp only [List.length_append, List.length_cons, Nat.mul_succ]; omega

private theorem avoiding_bank (B : Fin 3 → Vertices) (h : Pairwise fun i j => Disjoint (B i) (B j))
    (x y : ℕ) : ∃ j, x ∉ B j ∧ y ∉ B j := by
  classical
  let C (v : ℕ) := univ.filter fun j => v ∈ B j
  have hc (v) : (C v).card ≤ 1 := card_le_one.mpr fun i hi j hj => by
    by_contra hne
    exact disjoint_left.mp (h hne) (mem_filter.mp hi).2 (mem_filter.mp hj).2
  have hsmall := (card_union_le (C x) (C y)).trans (Nat.add_le_add (hc x) (hc y))
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt hsmall (by decide : 1+1 < (univ : Finset (Fin 3)).card))
  exact ⟨j, by simpa [C] using hj⟩

/-- At most `6n` candidate paths altogether, with at most `12n` edges in
short paths set aside. No route has yet been chosen. -/
theorem bank_wires {Q : Vertices} {E : Edges} {W : Finset Vertices} {D : ℝ}
    (hon : On Q E) (B : Fin 3 → Vertices) (hd : Pairwise fun i j => Disjoint (B i) (B j))
    (hh : ∀ j, Hits W (B j) D) : ∃ ws,
      Cover Wire.edges E ws (12*Q.card) ∧ (∀ w ∈ ws, Wire.Ready Q W D w) ∧
      ws.length ≤ 6*Q.card := by
  let bs := (List.finRange 3).map B
  let bags := bs.map fun b => Q \ b
  obtain ⟨fs,hsp,hr⟩ := Separator.split_local_edges bags E (fun {_ _} he => (hon he).1) (by
    intro x y he
    obtain ⟨j,hx,hy⟩ := avoiding_bank B hd x y
    have hj : B j ∈ bs := List.mem_map.mpr ⟨j, by simp, rfl⟩
    exact ⟨Q \ B j, List.mem_map_of_mem (f := fun b => Q \ b) hj,
      mem_sdiff.mpr ⟨(hon he).2.1,hx⟩, mem_sdiff.mpr ⟨(hon he).2.2,hy⟩⟩)
  obtain ⟨ws,hws,hg,hl⟩ := all_banks (List.forall₂_map_left_iff.mp hr) hsp.1 (fun b hb => by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb; exact hh j)
  have heq : gather id fs = E := gather_of_splits (by simpa using hsp)
  rw [heq] at hws
  have hlen : bs.length = 3 := by simp [bs]
  rw [hlen] at hws hl
  exact ⟨ws,hws.mono (by omega), hg, by omega⟩

end CyclePartition.Expander
