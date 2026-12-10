import Submission.Proof.FiberSweepSplice

/-! No restart per occupied strand. A tape can be made compatible with any
new family of disjoint rows at cost at most SIX outgoing fragments per
missing new adjacency (zero if none are missing). -/
namespace Research104.FiberSweep
noncomputable section
open List Finset
open scoped Classical
set_option linter.unusedSimpArgs false
variable {G : Type*}

def edges : List G → Finset (G×G)
  | [] | [_] => ∅
  | a::b::t => insert (a,b) (edges (b::t))

theorem edge_iff (a b : G) (w : List G) : (a,b) ∈ edges w ↔ [a,b] <:+: w := by
  induction w with
  | nil => simp [edges]
  | cons c w ih => cases w with
    | nil => simp [edges,List.infix_cons_iff,List.prefix_cons_iff]
    | cons d l =>
      rw [edges,mem_insert,ih]; conv_rhs => rw [List.infix_cons_iff]
      simp [List.prefix_cons_iff]

private theorem src {a b : G} {l : List G} (h : (a,b) ∈ edges l) : a ∈ l := (edge_iff .. |>.mp h).mem (by simp)

private theorem extend {w : List G} (nd : w.Nodup) {a b : G} {c : List G} (adj : [a,b] <:+: w) (old : b::c <:+: w) : a::b::c <:+: w := by
  obtain ⟨x,y,h⟩ := adj; obtain ⟨j,k,e⟩ := old
  have H : (x++[a])++b::y=j++b::(c++k) := by simpa [List.append_assoc] using h.trans e.symm
  have N : ((x++[a])++b::y).Nodup := by simpa [←h,List.append_assoc] using nd
  have J := H ▸ N; have nx : b ∉ x++[a] := fun z => (nodup_append'.mp N).2.2 z (by simp)
  have nj : b ∉ j := fun z => (nodup_append'.mp J).2.2 z (by simp)
  have len := congrArg (idxOf b) H; simp only [idxOf_append_of_notMem nx,idxOf_append_of_notMem nj,idxOf_cons_self,add_zero] at len
  obtain rfl := (append_inj_left H len).symm
  exact ⟨x,k,by simpa [List.append_assoc] using e⟩

private theorem splitRow (w : List G) (nd : w.Nodup) (a : G) (l : List G) (nr : (a::l).Nodup) (inW : a::l ⊆ w) :
    ∃ (head : List G) (rest : List (List G)), l=head++rest.flatten ∧ (∀ c ∈ (a::head)::rest, c <:+: w) ∧
      rest.length=((edges (a::l))\edges w).card := by
  induction l generalizing a with
  | nil => exact ⟨[],[],rfl,by simpa using (singleton_infix_iff a w).mpr (inW (by simp)),by simp [edges]⟩
  | cons b l ih =>
    obtain ⟨head,rest,hr,old,sz⟩ := ih b nr.of_cons (fun _ h => inW (by simp [h]))
    have n := (nodup_cons.mp nr).1
    by_cases adj : (a,b) ∈ edges w
    · refine ⟨b::head,rest,by simp [hr],?_,?_⟩
      · intro c hc; rcases List.mem_cons.mp hc with rfl|hc
        · exact extend nd ((edge_iff ..).mp adj) (old _ (by simp))
        · exact old _ (by simp [hc])
      · rw [edges,insert_sdiff_of_mem _ adj]; exact sz
    · refine ⟨[],(b::head)::rest,by simp [hr],?_,?_⟩
      · intro c hc; rcases List.mem_cons.mp hc with rfl|hc
        · exact (singleton_infix_iff a w).mpr (inW (by simp))
        · exact old _ hc
      · have fresh : (a,b) ∉ edges (b::l)\edges w := fun h => n (src (mem_sdiff.mp h).1)
        rw [edges,insert_sdiff_of_notMem _ adj,card_insert_of_notMem fresh,List.length_cons,sz]

/-- Every pair of consecutive labels suffices to recognize an entire
contiguous block in a nodup word. The singleton case needs membership. -/
theorem intact {w row : List G} (nd : w.Nodup) (nr : row.Nodup) (sub : row ⊆ w) (adj : edges row ⊆ edges w) : row <:+: w := by
  cases row with
  | nil => simp
  | cons a l =>
    obtain ⟨h,c,eq,old,sz⟩ := splitRow w nd a l nr sub
    rw [Finset.sdiff_eq_empty_iff_subset.mpr adj,Finset.card_empty] at sz
    obtain rfl := List.length_eq_zero_iff.mp sz; simp at eq; exact eq ▸ old _ (by simp)

def rowEdges (R : List (List G)) : Finset (G×G) := R.toFinset.biUnion edges

private theorem rowPieces (w : List G) (nd : w.Nodup) (R : List (List G)) (dr : R.flatten.Nodup) (inW : R.flatten ⊆ w) :
    ∃ P : List (List G), P.flatten <+ R.flatten ∧ (∀ c ∈ P, c <:+: w) ∧ P.length ≤ 2*(rowEdges R\edges w).card ∧
      ∀ row ∈ R, (row <:+: w ∧ row.Disjoint P.flatten) ∨ row <:+: P.flatten := by
  induction R with
  | nil => exact ⟨[],by simp,by simp,by simp,by simp⟩
  | cons u R ih =>
    obtain ⟨nu,nr,dj⟩ := nodup_append'.mp dr
    have inc (v : List G) (hv : v ∈ R) := (sublist_flatten_of_mem hv).subset
    obtain ⟨P,sub,old,len,rows⟩ := ih nr (fun _ ha => inW (List.mem_append_right u ha))
    have dj' : u.Disjoint P.flatten := fun _ h k => dj h (sub.subset k)
    have eq : rowEdges (u::R)=edges u ∪ rowEdges R := by simp [rowEdges]
    have cost : (rowEdges (u::R)\edges w).card=(edges u\edges w).card+(rowEdges R\edges w).card := by
      rw [eq,union_sdiff_distrib,card_union_of_disjoint]; apply Finset.disjoint_left.mpr
      rintro ⟨a,b⟩ ha hb; obtain ⟨l,hl,hit⟩ := mem_biUnion.mp (mem_sdiff.mp hb).1
      exact dj (src (mem_sdiff.mp ha).1) (inc l (List.mem_toFinset.mp hl) (src hit))
    by_cases ok : u <:+: w
    · refine ⟨P,sub.trans (sublist_append_right ..),old,len.trans (by rw [cost]; omega),?_⟩
      intro row h; rcases List.mem_cons.mp h with rfl|hr; exact Or.inl ⟨ok,dj'⟩; exact rows row hr
    · cases u with
      | nil => simp at ok
      | cons a l =>
        obtain ⟨head,rest,h,occ,cnt⟩ := splitRow w nd a l nu (fun _ ha => inW (List.mem_append_left _ ha))
        let Q := (a::head)::rest
        have flat : Q.flatten=a::l := by simp [Q,h]
        have nz : rest.length≠0 := by intro z; obtain rfl := List.length_eq_zero_iff.mp z; simp at h; exact ok (h ▸ occ _ (by simp))
        refine ⟨Q++P,?_,?_,?_,?_⟩
        · rw [List.flatten_append,flat,List.flatten_cons]; exact sub.append_left _
        · intro c hc; rcases List.mem_append.mp hc with h|h; exact occ c h; exact old c h
        · simp only [List.length_append,Q,List.length_cons,cost]; omega
        · intro row hr; rw [List.flatten_append,flat]; rcases List.mem_cons.mp hr with rfl|hr
          · exact Or.inr infix_append_left
          · rcases rows row hr with ⟨rw',ds⟩|s
            · exact Or.inl ⟨rw',fun g hg hin => (List.mem_append.mp hin).elim (fun mem => dj mem (inc row hr hg)) (ds hg)⟩
            · exact Or.inr (infix_append_of_infix_right s)

/-- Given an arbitrary incoming linearization and new oriented rows,
compile exactly the needed joins. The bill is zero on an unchanged slab;
there is NO additive term per slice or per uncut row. -/
theorem rewire (w : List G) (nd : w.Nodup) (R : List (List G)) (dr : R.flatten.Nodup) (inW : R.flatten ⊆ w) (m : Movie G w) :
    ∃ (w' : List G) (m' : Movie G w'), w'.Perm w ∧ (∀ u ∈ R, u <:+: w') ∧ m.states ⊆ m'.states ∧
      m'.stats.starts=m.stats.starts ∧ m'.stats.ends=m.stats.ends ∧ m'.stats.swaps=m.stats.swaps ∧
      m'.stats.seams ≤ m.stats.seams+6*(rowEdges R\edges w).card := by
  obtain ⟨P,sub,old,len,rows⟩ := rowPieces w nd R dr inW
  obtain ⟨m₀,hs,hb⟩ : ∃ m₀ : Movie G (w++[]), m.states=m₀.states ∧ m.stats=m₀.stats := by
    have swap {x z : List G} (h : x=z) (m : Movie G x) : ∃ v : Movie G z, m.states=v.states ∧ m.stats=v.stats := by subst z; exact ⟨m,rfl,rfl⟩
    exact swap (List.append_nil _).symm m
  obtain ⟨out,st,b,per⟩ := splice_script w [] P (by simpa) (dr.sublist sub) old m₀
  refine ⟨_,out,by simpa using per,?_,hs ▸ st,by rw [b,←hb],by rw [b,←hb],by rw [b,←hb],by rw [b,←hb]; dsimp; omega⟩
  intro u hu; rcases rows u hu with ⟨h,d⟩|h
  · simpa using untouched h d
  · simpa using (infix_append_of_infix_right (l₂ := skip w P.flatten) h)

end
end Research104.FiberSweep
