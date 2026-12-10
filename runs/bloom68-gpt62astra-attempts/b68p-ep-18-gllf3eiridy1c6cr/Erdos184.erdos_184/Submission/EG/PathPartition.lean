import Submission.EG.PathPartitionOdd

/-! Add a private leaf at each even vertex. In the resulting all-odd graph
`EG.lovasz_allOdd` gives exactly one end per vertex. Removing each leaf moves
its end to its old neighbor; the final indexing drops trivial paths. -/

namespace EG
namespace PathPacking

theorem budget_fresh {V : Vs} {E : Ed} (h : On V E) {a : ℕ} (ha : a ∉ V) : budget E a = 2 := by
  have hn : nbr E V a = ∅ := Finset.filter_eq_empty_iff.mpr fun _ _ he => ha (h _ _ he).1
  simp [budget,deg_eq_nbr h,hn]

theorem vertices_on {V : Vs} {E : Ed} (h : On V E) (x : ℕ) (t : List ℕ) (hx : x ∈ V)
    (hm : ∀ e ∈ links (x::t), e ∈ E) : ∀ z ∈ x::t, z ∈ V := by
  induction t generalizing x with
  | nil => simpa using hx
  | cons y t ih =>
    have hy := (h x y (hm _ (by simp [links]))).2.1
    exact fun z hz => (List.mem_cons.mp hz).elim (fun e => e ▸ hx)
      (ih y hy (fun e he => hm e (Multiset.mem_add.mpr (.inr he))) z)

/-- Delete the pendant edge `au`. Retain the singleton `[u]` if the whole
old path was `[a,u]`: its two ends are correctly counted at `u`. -/
theorem strip_leaf {V : Vs} {E : Ed} (h : On V E) {u a : ℕ} (hu : u ∈ V) (ha : a ∉ V)
    (hb : budget E u = 2) (pack : Packed (insert a V) (insert s(a,u) E)) : Packed V E := by
  have hau : a ≠ u := fun e => ha (e ▸ hu)
  have hm : s(a,u) ∉ E := fun he => ha (h _ _ he).1
  obtain ⟨D,hg,he,ht⟩ := pack
  have hca : (ends D).count a = 1 := by
    rw [ht a (Finset.mem_insert_self ..),budget_insert hm]; simp [budget_fresh h ha]
  have hae : a ∈ ends D := Multiset.count_pos.mp (by omega)
  obtain ⟨p,hp,hat⟩ := Multiset.mem_bind.mp hae
  obtain ⟨q,hpq,hqa,hqe,hqt⟩ := orient hat
  have hq := (hg p hp).perm hpq
  obtain ⟨x,t,rfl⟩ := List.exists_cons_of_ne_nil hq.1
  have ex : x = a := hqa
  subst x
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hp
  cases t with
  | nil =>
    simp only [ends,Multiset.cons_bind] at hca
    rw [← hqt] at hca
    simp [tips] at hca
  | cons y t =>
    have hay : s(a,y) ∈ insert s(a,u) E := by
      change s(a,y) ∈ (insert s(a,u) E).val
      rw [← he,edges,Multiset.cons_bind, ← hqe]; simp [links]
    have ey : y = u := by
      rcases Finset.mem_insert.mp hay with eq | bad
      · rcases Sym2.eq_iff.mp eq with m | m; exact m.2; exact (hau m.1).elim
      · exact (ha (h _ _ bad).1).elim
    subst y
    let D' := (u::t) ::ₘ R
    have he' : edges D' = E.val := by
      apply add_left_cancel (a := ({s(a,u)} : Multiset _))
      have hh : links p + edges R = {s(a,u)} + E.val := by
        simpa only [edges,Multiset.cons_bind,Finset.insert_val_of_notMem hm,Multiset.singleton_add] using he
      rw [← hqe,links,add_assoc] at hh
      simpa only [D',edges,Multiset.cons_bind] using hh
    have ht' : ends D' + {a} = ends (p ::ₘ R) + {u} := by
      have lens := tips_prepend a (p := u::t) (by simp)
      simp only [List.headD_cons, hqt] at lens
      simp only [D',ends,Multiset.cons_bind]
      calc
        _ = (tips (u::t) + {a}) + R.bind tips := by ac_rfl
        _ = _ := by rw [← lens]; ac_rfl
    have cnt (z : ℕ) := congrArg (Multiset.count z) ht'
    simp only [Multiset.count_add,Multiset.count_singleton] at cnt
    have na : a ∉ ends D' := by
      have := cnt a
      rw [hca] at this
      simp only [if_true,if_neg hau,add_zero] at this
      apply Multiset.count_eq_zero.mp; omega
    have hg' : Valid (insert a V) D' := by
      intro l hl
      rcases Multiset.mem_cons.mp hl with rfl | hR
      · exact ⟨by simp,(List.nodup_cons.mp hq.2.1).2,fun z hz => hq.2.2 z (.tail _ hz)⟩
      · exact hg _ (Multiset.mem_cons_of_mem hR)
    refine ⟨D',?_,he',?_⟩
    · intro l hl
      have g := hg' l hl
      obtain ⟨z,b,rfl⟩ := List.exists_cons_of_ne_nil g.1
      have hzV := g.2.2 z List.mem_cons_self
      have hza : z ≠ a := fun e => na (e ▸ Multiset.mem_bind.mpr ⟨_,hl,by simp [tips]⟩)
      exact ⟨g.1,g.2.1,vertices_on h z b ((Finset.mem_insert.mp hzV).resolve_left hza)
        (fun e hm' => (show e ∈ E.val from he' ▸ Multiset.mem_bind.mpr ⟨_,hl,hm'⟩))⟩
    · intro z hz
      have hza : z ≠ a := fun e => ha (e ▸ hz)
      have hz' := ht z (Finset.mem_insert_of_mem hz)
      rw [budget_insert hm] at hz'
      have eqn := cnt z
      by_cases hzu : z = u <;> simp_all

/-- The private-leaf reduction, inducting on the number of still-even vertices
of the augmented graph (not on the increasing total number of vertices). -/
theorem packed_via_leaves {V : Vs} {E : Ed} (h : On V E) : Packed V E := by
  by_cases hev : ∃ u ∈ V, budget E u = 2
  · obtain ⟨u,hu,hb⟩ := hev
    obtain ⟨a,ha⟩ := V.exists_notMem
    have hau : a ≠ u := fun e => ha (e ▸ hu)
    have hm : s(a,u) ∉ E := fun he => ha (h _ _ he).1
    have hon : On (insert a V) (insert s(a,u) E) := by
      intro x y he
      rcases Finset.mem_insert.mp he with eq | old
      · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [hu,hau,hau.symm]
      · obtain ⟨hx,hy,hxy⟩ := h _ _ old
        exact ⟨Finset.mem_insert_of_mem hx, Finset.mem_insert_of_mem hy,hxy⟩
    have hset : (insert a V).filter (fun z => budget (insert s(a,u) E) z = 2) =
        (V.filter (fun z => budget E z = 2)).erase u := by
      ext z
      by_cases hza : z = a <;> by_cases hzu : z = u <;>
        simp_all [budget_insert hm,budget_fresh h ha]
    have hlt : ((insert a V).filter (fun z => budget (insert s(a,u) E) z = 2)).card <
        (V.filter (fun z => budget E z = 2)).card := by
      rw [hset]; exact Finset.card_lt_card (Finset.erase_ssubset (Finset.mem_filter.mpr ⟨hu,hb⟩))
    exact strip_leaf h hu ha hb (packed_via_leaves hon)
  · have ho (z) (hz : z ∈ V) : Odd (nbr E V z).card := by
      have hn : budget E z ≠ 2 := fun e => hev ⟨z,hz,e⟩
      rw [budget,deg_eq_nbr h] at hn
      rw [Nat.odd_iff]; omega
    obtain ⟨D,hg,he,ht,-,-⟩ := lovasz_allOdd h ho
    exact ⟨D,hg,he,fun z hz => by rw [ht,Multiset.count_eq_one_of_mem V.nodup hz,budget_of_odd h (ho z hz)]⟩
termination_by (V.filter (fun z => budget E z = 2)).card

end PathPacking

/-- The edges of a finite simple graph partition into at most `|V|` nontrivial
simple paths, with at most two terminal occurrences at every vertex. -/
theorem pathPartition_of_on {V : Vs} {E : Ed} (h : On V E) : PathPartition V E := by
  obtain ⟨D,hg,he,ht⟩ := PathPacking.packed_via_leaves h
  exact PathPacking.index_pack hg he (fun z hz => (ht z hz).trans_le (PathPacking.budget_bounds E z).2)

end EG
