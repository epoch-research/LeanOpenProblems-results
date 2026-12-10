import Submission.Proof.FiberSweepBudget

/-! The cost of changing a linear extension of disjoint ordered strands.
Move only the wanted intact pieces to the tail, leaving ALL other positions
in their old relative order. Unaffected strands, however numerous, do not
appear as outgoing seam fragments. -/
namespace Research104.FiberSweep
noncomputable section
open List
open scoped Classical
set_option linter.unusedSimpArgs false
variable {G : Type*}

private theorem transfer {u v : List G} (eq : u=v) (m : Movie G u) : ∃ m' : Movie G v, m.states=m'.states ∧ m.stats=m'.stats := by subst v; exact ⟨m,rfl,rfl⟩

def skip (w c : List G) := w.filter (fun a => decide (a ∉ c))

private theorem skip_one (x c y : List G) (nd : (x++c++y).Nodup) : skip (x++c++y) c=x++y := by
  have dx := (nodup_append'.mp (nodup_append'.mp nd).1).2.2
  have dy := (nodup_append'.mp nd).2.2
  simp only [skip,filter_append]
  rw [filter_eq_self.mpr (by simpa only [decide_eq_true_eq] using (fun a ha => @dx a ha)),filter_eq_nil_iff.mpr (by simp),filter_eq_self.mpr (by
    simp only [decide_eq_true_eq]; exact fun z hz hc => dy (mem_append_right x hc) hz)]
  simp

private theorem skip_twice (w c d : List G) : skip (skip w c) d=skip w (c++d) := by
  simp only [skip,filter_filter]; apply filter_congr; intro a _; simp [not_or,Bool.and_comm]

private theorem pull (w done_ c : List G) (nd : (w++done_).Nodup) (hc : c <:+: w) (m : Movie G (w++done_)) :
    ∃ m' : Movie G (skip w c++(done_++c)), m.states ⊆ m'.states ∧
      m'.stats={m.stats with seams := m.stats.seams+3} ∧ (skip w c++(done_++c)).Perm (w++done_) := by
  obtain ⟨x,y,h⟩ := hc; subst w
  have eq := skip_one x c y (nodup_append'.mp nd).1
  let u := x++c++y++done_
  let chunks := [x,y++done_,c]
  let e : Edit G u chunks.flatten := Edit.seam u chunks (by
    have hnd : (x++c++(y++done_)).Nodup := by simpa [List.append_assoc] using nd
    intro z hz; simp only [chunks,List.mem_cons,List.not_mem_nil,or_false] at hz; rcases hz with rfl|rfl|rfl
    · exact (nodup_append'.mp (nodup_append'.mp nd).1).1 |> nodup_append'.mp |>.1
    · exact (nodup_append'.mp hnd).2.1
    · exact (nodup_append'.mp (nodup_append'.mp (nodup_append'.mp nd).1).1).2.1) (by
      intro z hz; simp only [chunks,List.mem_cons,List.not_mem_nil,or_false] at hz; rcases hz with rfl|rfl|rfl
      · exact ⟨[],c++y++done_,by simp [u,List.append_assoc]⟩
      · exact ⟨x++c,[],by simp [u,List.append_assoc]⟩
      · exact ⟨x,y++done_,by simp [u,List.append_assoc]⟩)
  obtain ⟨out,st,bill⟩ := transfer (show chunks.flatten=skip (x++c++y) c++(done_++c) by rw [eq]; simp [chunks,List.append_assoc]) (m.step e)
  refine ⟨out,st ▸ Finset.subset_insert ..,by rw [←bill]; rfl,?_⟩
  rw [eq]; simpa [List.append_assoc] using (perm_append_comm (l₁ := y++done_) (l₂ := c)).append_left x

/-- Extract disjoint old fragments in prescribed order. The remainder is
exactly a filter of the old word, not a new concatenation of every unaffected
strand. No sign or sampled bits occur in this compiler. -/
theorem splice_script (w done_ : List G) (pieces : List (List G)) (nd : (w++done_).Nodup)
    (dp : pieces.flatten.Nodup) (old : ∀ c ∈ pieces, c <:+: w) (m : Movie G (w++done_)) :
    ∃ m' : Movie G (skip w pieces.flatten++(done_++pieces.flatten)), m.states ⊆ m'.states ∧
      m'.stats={m.stats with seams := m.stats.seams+3*pieces.length} ∧
      (skip w pieces.flatten++(done_++pieces.flatten)).Perm (w++done_) := by
  induction pieces generalizing w done_ with
  | nil =>
    obtain ⟨out,st,b⟩ := transfer (show w++done_=skip w ([] : List (List G)).flatten++(done_++[].flatten) by simp [skip]) m
    exact ⟨out,st.le,by rw [←b]; simp,by simp [skip]⟩
  | cons c cs ih =>
    obtain ⟨m₁,s₁,b₁,p₁⟩ := pull w done_ c nd (old c (by simp)) m
    have no (u : List G) (hu : u ∈ cs) : u.filter (fun a => decide (a ∉ c))=u := by
      apply filter_eq_self.mpr; intro a ha; apply decide_eq_true; intro hc
      exact (nodup_append'.mp dp).2.2 hc (mem_flatten.mpr ⟨u,hu,ha⟩)
    obtain ⟨m₂,s₂,b₂,p₂⟩ := ih (skip w c) (done_++c) (p₁.nodup_iff.mpr nd) (nodup_append'.mp dp).2.1 (fun u hu => by
      have h := (old u (by simp [hu])).filter (fun a => decide (a ∉ c)); rwa [no u hu] at h) m₁
    have eq : skip (skip w c) cs.flatten++((done_++c)++cs.flatten)=skip w (c::cs).flatten++(done_++(c::cs).flatten) := by simp [skip_twice,List.append_assoc]
    obtain ⟨out,st,b⟩ := transfer eq m₂; refine ⟨out,st ▸ s₁.trans s₂,?_,eq ▸ (p₂.trans p₁)⟩
    rw [←b,b₂,b₁]; simp [Nat.mul_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

/-- Uncharged rows are still intact in the result. -/
theorem untouched {w row moved : List G} (h : row <:+: w) (d : List.Disjoint row moved) : row <:+: skip w moved++moved := by
  apply infix_append_of_infix_left; have H := h.filter (fun a => decide (a ∉ moved)); rw [filter_eq_self.mpr (by simpa only [decide_eq_true_eq] using (fun a ha => @d a ha))] at H; exact H

end
end Research104.FiberSweep
