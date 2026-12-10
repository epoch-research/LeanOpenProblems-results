import Submission.EGPacking
import Submission.EGJoinBudget

/-!
# Joining batches through a router

Route from the last vertex of each leg to the first of the next leg, with
the last request returning to the start of the batch. The spent edge set
persists between requests and batches. The forbidden vertex set grows
within a batch but is reset between batches.
-/

namespace EG
namespace Join

/-- Fill a suffix of a batch, ultimately returning to `z`. Reserve `k` more
requests with terminal multiset `d` for batches not yet started. -/
theorem fill_to {V P W : Finset ℕ} {E : Edges} {q : ℕ} (hr : Router V E P W q)
    (z k : ℕ) (d : Multiset ℕ) (ls : List Leg) (hnd : (demand z ls).Nodup)
    (hin : ∀ t ∈ demand z ls, t ∈ W ∧ t ∉ P) {F : Edges} {Z : Finset ℕ} (hs : Stock E P F)
    (hf : Fits V.card q P F (ls.length + k) (demand z ls + d))
    (hz : Z.card + ls.length*(20*q^2) ≤ V.card / (10*q)) :
    ∃ (ps : List Piece) (G : Edges), Filling P Z ls ps ∧ G.val = F.val + wires z ps ∧
      Stock E P G ∧ Fits V.card q P G k d := by
  induction ls generalizing F Z with
  | nil =>
    exact ⟨[], F, Filling.nil P Z, by simp [wires], hs, by simpa [demand] using hf⟩
  | cons l ls ih =>
    have nd := Multiset.nodup_add.mp hnd
    have hx := hin l.b (by simp [demand])
    have hy := hin (start z ls) (by simp [demand])
    have hxy : l.b ≠ start z ls := by simpa using nd.1
    have hf' : Fits V.card q P F ((ls.length+k)+1) (({l.b} + {start z ls}) + (demand z ls + d)) := by
      simpa only [List.length_cons, Nat.succ_add, demand, add_assoc, Nat.zero_add] using hf
    obtain ⟨m, F', hne, hm, hP, hF', hs', hf', hz'⟩ :=
      route_step hr hx.1 hy.1 hxy hx.2 hy.2 hs hf' hz
    obtain ⟨ps, G, hfill, hG, hstock, hfit⟩ := ih nd.2.1
      (fun t ht => hin t (Multiset.mem_add.mpr (Or.inr ht))) hs' hf' hz'
    refine ⟨(l,m) :: ps, G, hfill.cons l hne hm hP, ?_, hstock, hfit⟩
    rw [hG, hF', wires, hfill.legs, add_assoc]

/-- Reset the forbidden vertices, fill a whole batch and certify its cost. -/
theorem fill_batch {V P W : Finset ℕ} {E F : Edges} {q k : ℕ} {d : Multiset ℕ}
    (hq : 10^6 ≤ q) (hr : Router V E P W q) (ls : List Leg) (hok : BatchOK P W ls)
    (hw : ls.length ≤ V.card / q^8) (hs : Stock E P F)
    (hf : Fits V.card q P F (ls.length+k) (↑(ls.flatMap Leg.ends) + d)) :
    ∃ (G : Edges) (a : Multiset Edge), Stock E P G ∧ Fits V.card q P G k d ∧
      G.val = F.val + a ∧ Cost (↑(ls.flatMap Leg.edges) + a) 1 := by
  obtain ⟨hnd, hin⟩ := demand_ok hok
  obtain ⟨ps, G, hfill, hG, hs', hf'⟩ := fill_to hr (start 0 ls) k d ls hnd hin (Z := ∅) hs
    (by rwa [demand_cycle]) (by simpa using width_allowance hq hw)
  exact ⟨G, _, hs', hf', hG, filling_cost hok hfill⟩

/-- Return just the *new* connector multiset in the cost certificate; the
initial spent edges may already have been paid for by preceding batches. -/
theorem route_batches {V P W : Finset ℕ} {E : Edges} {q : ℕ} (hq : 10^6 ≤ q)
    (hr : Router V E P W q) (bs : Batches) (hok : ∀ ls ∈ bs, BatchOK P W ls)
    (hw : ∀ ls ∈ bs, ls.length ≤ V.card / q^8) {F : Edges} (hs : Stock E P F)
    (hf : Fits V.card q P F bs.flatten.length (↑(jobEnds bs))) :
    ∃ (G : Edges) (a : Multiset Edge), Stock E P G ∧ G.val = F.val + a ∧
      Cost (jobEdges bs + a) bs.length := by
  induction bs generalizing F with
  | nil => exact ⟨F, 0, hs, by simp, by simpa [jobEdges] using Cost.zero⟩
  | cons ls bs ih =>
    have hfit : Fits V.card q P F (ls.length + bs.flatten.length)
        (↑(ls.flatMap Leg.ends) + ↑(jobEnds bs)) := by
      simpa only [jobEnds, List.flatten_cons, List.length_append, List.flatMap_append,
        Multiset.coe_add] using hf
    obtain ⟨F', a, hs', hf', hF', hc⟩ :=
      fill_batch hq hr ls (hok ls List.mem_cons_self) (hw ls List.mem_cons_self) hs hfit
    obtain ⟨G, b, hstock, hG, hcost⟩ := ih (fun t ht => hok t (List.mem_cons_of_mem _ ht))
      (fun t ht => hw t (List.mem_cons_of_mem _ ht)) hs' hf'
    refine ⟨G, a + b, hstock, by rw [hG, hF', add_assoc], ?_⟩
    have he : jobEdges (ls :: bs) = ↑(ls.flatMap Leg.edges) + jobEdges bs := by simp [jobEdges]
    simpa only [he, List.length_cons, Nat.succ_eq_add_one, add_assoc, add_left_comm, add_comm] using hc.add hcost

/-- Original edges have *both* endpoints outside the reservoir. -/
theorem jobs_outside {P W : Finset ℕ} {bs : Batches} (hok : ∀ ls ∈ bs, BatchOK P W ls)
    {e : Edge} (he : e ∈ jobEdges bs) (x : ℕ) (hx : x ∈ e) : x ∉ P := by
  obtain ⟨l, hl, he⟩ := List.mem_flatMap.mp (show e ∈ bs.flatten.flatMap Leg.edges from he)
  obtain ⟨ls, hls, hl⟩ := List.mem_flatten.mp hl
  exact ((hok ls hls).2 l hl).2.2 x (chain_vertices _ _ he x hx)

end Join

set_option linter.unusedVariables false in
/-- Close each nonempty batch into one simple ring. Graph validity and the
room hypothesis are not needed once the router and the packing estimates
are given. -/
theorem join_batches {V : Finset ℕ} {E : Edges} {P W : Finset ℕ} {q : ℕ}
    (hv : Valid V E) (hq : 10^6 ≤ q) (hn : q^1000 ≤ V.card) (hr : Router V E P W q)
    (bs : Batches) (hok : ∀ ls ∈ bs, BatchOK P W ls) (hsub : jobEdges bs ≤ E.val)
    (hnjobs : bs.flatten.length ≤ 2*(V.card^2 / q^24)) (hw : ∀ ls ∈ bs, ls.length ≤ V.card / q^8)
    (hend : ∀ x, (jobEnds bs).count x ≤ 2*(V.card / (1000*q))) :
    ∃ F : Edges, F ⊆ E ∧ jobEdges bs ≤ F.val ∧ Cost F.val bs.length := by
  classical
  have hs : Join.Stock E P ∅ := ⟨Finset.empty_subset _, by simp⟩
  have hf : Join.Fits V.card q P ∅ bs.flatten.length (↑(jobEnds bs)) := by
    refine ⟨by simpa using Join.size_allowance hq hnjobs, ?_⟩
    intro x _
    simpa [neigh] using (hend x).trans (Join.load_allowance hq)
  obtain ⟨G, a, hstock, ha, hc⟩ := Join.route_batches hq hr bs hok hw hs hf
  have hGa : G.val = a := by simpa using ha
  let O : Edges := ⟨jobEdges bs, Multiset.nodup_of_le hsub E.nodup⟩
  have hO : O ⊆ E := Finset.val_le_iff.mp hsub
  have hd : Disjoint O G := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hg
    induction e using Sym2.ind with
    | h x y =>
      rcases hstock.incident x y hg with hx | hy
      · exact Join.jobs_outside hok he x (Sym2.mem_mk_left ..) hx
      · exact Join.jobs_outside hok he y (Sym2.mem_mk_right ..) hy
  refine ⟨O.disjUnion G hd, ?_, Multiset.le_add_right (jobEdges bs) G.val, ?_⟩
  · rw [Finset.disjUnion_eq_union]; exact Finset.union_subset hO hstock.sub
  · change Cost (jobEdges bs + G.val) bs.length
    rwa [hGa]

end EG
