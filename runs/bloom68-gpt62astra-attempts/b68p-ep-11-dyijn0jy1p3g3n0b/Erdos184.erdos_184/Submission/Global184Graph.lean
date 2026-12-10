import Submission.ClusterDefs
import Submission.Cover184Words

/-! # Exact deletions in the edge-set and polygon representations -/

namespace EG184.Global

variable {V : Type*} {E F : Finset (Sym2 V)}

theorem proper_sub (hE : proper E) (hF : F ⊆ E) : proper F := fun e he => hE e (hF he)

theorem supported_sub {U : Finset V} (hE : supported E U) (hF : F ⊆ E) : supported F U :=
  fun e he => hE e (hF he)

theorem bound_mono {k l : ℝ} (h : bound E k) (hkl : k ≤ l) : bound E l := by
  obtain ⟨D,hp,hg,hc⟩ := h
  exact ⟨D,hp,hg,hc.trans hkl⟩

theorem bound_singles (E : Finset (Sym2 V)) : bound E E.card := by
  obtain ⟨D,hp,hg,hc⟩ := CoverPacking.singles E.val
  exact ⟨D,hp,hg,by exact_mod_cast hc.le⟩

open scoped Classical in
/-- Glue two exact multiset partitions across deletion of a sub-finset. -/
theorem bound_restore {a b : ℝ} (hF : F ⊆ E) (hr : bound (E \ F) a) (hf : bound F b) :
    bound E (a + b) := by
  classical
  obtain ⟨D,hD,hg,hc⟩ := hr
  obtain ⟨P,hP,hg',hc'⟩ := hf
  refine ⟨D + P, ?_, fun p hp => (Multiset.mem_add.mp hp).elim (hg p) (hg' p), ?_⟩
  · change (D + P).bind _ = _
    rw [Multiset.add_bind, hD, hP, Finset.sdiff_val, Multiset.sub_add_cancel (Finset.val_le_iff.mpr hF)]
  · simpa only [Multiset.card_add, Nat.cast_add] using add_le_add hc hc'

theorem mem_adj_iff (hE : proper E) {v w : V} : w ∈ adj E v ↔ s(v,w) ∈ E := by
  classical
  simp only [adj, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_erase, Sym2.mem_toFinset]
  constructor
  · rintro ⟨e, ⟨he,hv⟩,hne,hw⟩
    rwa [← (Sym2.mem_and_mem_iff hne.symm).mp ⟨hv,hw⟩]
  · intro he
    exact ⟨_, ⟨he, Sym2.mem_mk_left _ _⟩,
      fun h => hE _ he (Sym2.mk_isDiag_iff.mpr h.symm), Sym2.mem_mk_right _ _⟩

theorem adj_sub (hE : proper E) (hF : F ⊆ E) (v : V) : adj F v ⊆ adj E v :=
  fun _ hw => (mem_adj_iff hE).mpr (hF ((mem_adj_iff (proper_sub hE hF)).mp hw))

theorem active_mem {v : V} {U : Finset V} (hE : proper E) (hU : supported E U)
    (hv : (adj E v).Nonempty) : v ∈ U := by
  obtain ⟨w,hw⟩ := hv
  exact hU _ ((mem_adj_iff hE).mp hw) _ (Sym2.mem_mk_left _ _)

open scoped Classical in
noncomputable def closed (E : Finset (Sym2 V)) (S : Finset V) := S ∪ S.biUnion (adj E)

noncomputable abbrev highExp : ℝ := 9999/10000

open scoped Classical in
noncomputable def high (E : Finset (Sym2 V)) (S : Finset V) :=
  S.filter (fun v => ((closed E S).card : ℝ) ^ highExp ≤ ((adj E v).card : ℝ))

theorem subset_closed (E : Finset (Sym2 V)) (S : Finset V) : S ⊆ closed E S := by
  classical
  exact fun _ h => Finset.mem_union_left _ h

theorem star_inside (hE : proper E) {S : Finset V} {v w : V} (hv : v ∈ S) (hw : w ∈ adj E v) :
    s(v,w) ∈ inside E (closed E S) := by
  classical
  refine Finset.mem_filter.mpr ⟨(mem_adj_iff hE).mp hw, fun z hz => ?_⟩
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact subset_closed E S hv
  · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨_,hv,hw⟩)

theorem adj_inside_closed (hE : proper E) {S : Finset V} {v : V} (hv : v ∈ S) :
    adj (inside E (closed E S)) v = adj E v := by
  classical
  have hsub : inside E (closed E S) ⊆ E := Finset.filter_subset ..
  exact Finset.Subset.antisymm (adj_sub hE hsub v) (fun _ hw =>
    (mem_adj_iff (proper_sub hE hsub)).mpr (star_inside hE hv hw))

open scoped Classical in
theorem degree_lt_of_removed (hE : proper E) {v w : V} (hw : w ∈ adj E v) (he : s(v,w) ∈ F) :
    (adj (E \ F) v).card < (adj E v).card := by
  classical
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset (adj_sub hE Finset.sdiff_subset v)).mpr
    ⟨w,hw, fun h => (Finset.mem_sdiff.mp ((mem_adj_iff (proper_sub hE Finset.sdiff_subset)).mp h)).2 he⟩)

private theorem vertices_of_edge {p : List V} {e : Sym2 V} (he : e ∈ edges p) {v : V}
    (hv : v ∈ e) : v ∈ p := by
  induction p with
  | nil => simp [edges] at he
  | cons a l ih =>
    cases l with
    | nil => simp [edges] at he
    | cons b t =>
      rcases List.mem_cons.mp he with rfl | ht
      · rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
      · exact List.mem_cons_of_mem _ (ih ht)

private theorem path_edges_nodup {p : List V} (h : p.Nodup) : (edges p).Nodup := by
  induction p with
  | nil => exact List.nodup_nil
  | cons a l ih =>
    cases l with
    | nil => exact List.nodup_nil
    | cons b t =>
      have hh := List.nodup_cons.mp h
      exact List.nodup_cons.mpr ⟨fun he => hh.1 (vertices_of_edge he (Sym2.mem_mk_left _ _)), ih hh.2⟩

/-- Closing a simple path of at least three vertices does not duplicate an edge. -/
private theorem cycle_edges_nodup {p : List V} (h : cycle p) : (edges p).Nodup := by
  obtain ⟨a,l,rfl,hn,hl⟩ := h
  match l with
  | [] | [_] => simp at hl
  | b :: c :: t =>
    have ha := (List.nodup_cons.mp hn).1
    have hpath : ((b :: c :: t) ++ [a]).Nodup := by
      apply List.nodup_append.mpr
      exact ⟨(List.nodup_cons.mp hn).2, by simp, fun x hx y hy hxy =>
        ha ((hxy.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
    refine List.nodup_cons.mpr ⟨?_, path_edges_nodup hpath⟩
    intro he
    rcases List.mem_cons.mp he with he | he
    · have hc := he ▸ Sym2.mem_mk_left a b
      rcases Sym2.mem_iff.mp hc with hab | hac
      · exact ha (hab ▸ List.mem_cons_self)
      · exact ha (hac ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    · exact (List.nodup_cons.mp hpath).1 (vertices_of_edge he (Sym2.mem_mk_right a b))

private theorem last_link (a b : V) (l : List V) :
    ∃ z ∈ b :: l, s(a,z) ∈ edges ((b :: l) ++ [a]) := by
  induction l generalizing b with
  | nil => exact ⟨b,List.mem_cons_self,List.mem_cons.mpr (Or.inl Sym2.eq_swap)⟩
  | cons c t ih =>
    obtain ⟨z,hz,he⟩ := ih c
    exact ⟨z,List.mem_cons_of_mem _ hz,List.mem_cons_of_mem _ he⟩

/-- Two links of a word at an interior vertex. -/
private theorem inner_links {a b v : V} {l : List V} (hv : v ∈ l)
    (h : (a :: (l ++ [b])).Nodup) :
    ∃ x y, x ≠ y ∧ s(v,x) ∈ edges (a :: (l ++ [b])) ∧ s(v,y) ∈ edges (a :: (l ++ [b])) := by
  induction l generalizing a with
  | nil => simp at hv
  | cons c t ih =>
    rcases List.mem_cons.mp hv with rfl | hv
    · have hleft : s(v,a) ∈ edges (a :: ((v :: t) ++ [b])) := List.mem_cons.mpr (Or.inl Sym2.eq_swap)
      cases t with
      | nil => exact ⟨a,b,fun hab => (List.nodup_cons.mp h).1 (by simp [hab]),hleft,
          List.mem_cons_of_mem _ List.mem_cons_self⟩
      | cons d t => exact ⟨a,d,fun had => (List.nodup_cons.mp h).1 (by simp [had]),hleft,
          List.mem_cons_of_mem _ List.mem_cons_self⟩
    · obtain ⟨x,y,hxy,hx,hy⟩ := ih hv (List.nodup_cons.mp h).2
      exact ⟨x,y,hxy,List.mem_cons_of_mem _ hx,List.mem_cons_of_mem _ hy⟩

private theorem cycle_links {p : List V} (hp : cycle p) {v : V} (hv : v ∈ p) :
    ∃ x y, x ≠ y ∧ s(v,x) ∈ edges p ∧ s(v,y) ∈ edges p := by
  obtain ⟨a,l,rfl,hn,hl⟩ := hp
  match l with
  | [] | [_] => simp at hl
  | b :: c :: t =>
    have ha := (List.nodup_cons.mp hn).1
    have hb := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
    by_cases hva : v = a
    · subst v
      obtain ⟨z,hz,he⟩ := last_link a c t
      exact ⟨b,z,fun hbz => hb (hbz ▸ hz),List.mem_cons_self,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)⟩
    by_cases hvb : v = b
    · subst v
      exact ⟨a,c,fun hac => ha (by simp [hac]),List.mem_cons.mpr (Or.inl Sym2.eq_swap),
        List.mem_cons_of_mem _ List.mem_cons_self⟩
    have htail : ((b :: c :: t) ++ [a]).Nodup := List.nodup_append.mpr
      ⟨(List.nodup_cons.mp hn).2, by simp, fun x hx y hy hxy =>
        ha ((hxy.trans (List.mem_singleton.mp hy)) ▸ hx)⟩
    have hvc : v ∈ c :: t := by simpa [hva,hvb] using hv
    obtain ⟨x,y,hxy,hx,hy⟩ := inner_links hvc htail
    exact ⟨x,y,hxy,List.mem_cons_of_mem _ hx,List.mem_cons_of_mem _ hy⟩

open scoped Classical in
theorem cycle_batch {p : List V} (hp : cycle p) : bound (edges p).toFinset 1 := by
  classical
  refine ⟨{p}, ?_, fun l hl => (Multiset.mem_singleton.mp hl) ▸ Or.inr hp, by simp⟩
  change ({p} : Multiset _).bind _ = _
  rw [Multiset.singleton_bind, List.toFinset_val, List.dedup_eq_self.mpr (cycle_edges_nodup hp)]

open scoped Classical in
theorem cycle_degree_drop {p : List V} (hp : cycle p) (hE : proper E)
    (hsub : (edges p).toFinset ⊆ E) {v : V} (hv : v ∈ p.toFinset) :
    (adj (E \ (edges p).toFinset) v).card + 2 ≤ (adj E v).card := by
  classical
  let F := (edges p).toFinset
  obtain ⟨x,y,hxy,hx,hy⟩ := cycle_links hp (List.mem_toFinset.mp hv)
  have old {w : V} (h : s(v,w) ∈ edges p) : w ∈ adj E v :=
    (mem_adj_iff hE).mpr (hsub (List.mem_toFinset.mpr h))
  have gone {w : V} (h : s(v,w) ∈ edges p) : w ∉ adj (E \ F) v := fun hw =>
    (Finset.mem_sdiff.mp ((mem_adj_iff (proper_sub hE Finset.sdiff_subset)).mp hw)).2 (List.mem_toFinset.mpr h)
  have hle : adj (E \ F) v ⊆ (adj E v).erase x := fun w hw =>
    Finset.mem_erase.mpr ⟨fun he => gone hx (he ▸ hw),adj_sub hE Finset.sdiff_subset _ hw⟩
  have hlt := Finset.card_lt_card ((Finset.ssubset_iff_of_subset hle).mpr
    ⟨y,Finset.mem_erase.mpr ⟨hxy.symm,old hy⟩,gone hy⟩)
  have hc := Finset.card_erase_add_one (old hx)
  change (adj (E \ F) v).card + 2 ≤ _
  omega

end EG184.Global
