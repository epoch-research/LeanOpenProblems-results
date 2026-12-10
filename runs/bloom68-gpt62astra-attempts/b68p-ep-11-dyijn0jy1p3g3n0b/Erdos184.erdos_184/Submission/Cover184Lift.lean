import Submission.Cover184Words

/-! # Lifting a filled template to pieces

An all-real template with distinct colors lifts to a simple cycle: the port
vertices are distinct in the cover, and the colors are distinct outside it.
A template using even one dummy is instead spent as at most `2 * A.card`
single edges. Dummies themselves have no edges.
-/

namespace EG184.CoverPacking

variable {V : Type*}

open scoped Classical in
noncomputable def missing (P : Multiset (Token V)) : ℕ :=
  (P.filter (fun t => t.2 = none)).card

private def beads (r : V) : List (Token V) → List V
  | [] => []
  | t :: ts => t.1.1 :: t.2.getD r :: beads r ts

private theorem beads_len (r : V) (L : List (Token V)) : (beads r L).length = 2 * L.length := by
  induction L with | nil => rfl | cons t ts ih => simp only [beads, List.length_cons, ih]; omega

private theorem beads_head (r : V) (ts : List (Token V)) :
    (beads r ts).headD r = (ts.map fun t => t.1.1).headD r := by cases ts <;> rfl

private theorem firsts {r : V} {l : List V} {L : List (Token V)} (hk : L.map Prod.fst = chain r l) :
    (L.map fun t => t.1.1) = l := by
  simpa only [List.map_map, Function.comp_def, chain_fst] using congrArg (List.map Prod.fst) hk

private theorem beads_vertices (r : V) (L : List (Token V)) (hr : ∀ t ∈ L, ∃ z, t.2 = some z) :
    (beads r L : Multiset V) = ((L.map fun t => t.1.1) : Multiset V) + (L.filterMap Prod.snd : Multiset V) := by
  induction L with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨hr,hrs⟩ := List.forall_mem_cons.mp hr
    obtain ⟨z,hz⟩ := hr
    rw [beads, List.map_cons, List.filterMap_cons, hz]; simp only [Option.getD_some, ← Multiset.cons_coe,
      Multiset.cons_add, Multiset.add_cons, ih hrs]
    exact Multiset.cons_swap ..

private theorem foot_two (x z r : V) (l : List V) :
    (edges (x :: z :: (l ++ [r])) : Multiset (Sym2 V)) =
      ({s(z,x)} + {s(z,l.headD r)}) + (edges (l ++ [r]) : Multiset _) := by
  rw [Sym2.eq_swap (a := z) (b := x), add_assoc, Multiset.singleton_add, Multiset.singleton_add]
  cases l <;> rfl

private theorem beads_edges (r : V) (l : List V) (L : List (Token V))
    (hk : L.map Prod.fst = chain r l) (hr : ∀ t ∈ L, ∃ z, t.2 = some z) :
    (edges (beads r L ++ [r]) : Multiset (Sym2 V)) = tracks (L : Multiset (Token V)) := by
  induction l generalizing L with
  | nil => cases L <;> simp_all [chain, beads, edges, tracks]
  | cons x xs ih =>
    cases L with
    | nil => simp [chain] at hk
    | cons t ts =>
      obtain ⟨hk,hks⟩ := List.cons.inj hk
      obtain ⟨ht,hrs⟩ := List.forall_mem_cons.mp hr
      obtain ⟨z,hz⟩ := ht
      simp only [beads, List.cons_append, hz, Option.getD_some, foot_two, beads_head, firsts hks,
        ih ts hks hrs, ← Multiset.cons_coe, tracks, Multiset.cons_bind, track, hk]

private theorem all_real_cycle {A : Finset V} {x : V} {xs : List V} (hp : Pattern A (x::xs))
    (L : List (Token V)) (hk : L.map Prod.fst = chain x (x::xs))
    (hd : (L.filterMap Prod.snd).Nodup) (hr : ∀ t ∈ L, ∃ z, t.2 = some z ∧ z ∉ A) :
    cycle (beads x L ++ [x]) ∧
      (edges (beads x L ++ [x]) : Multiset (Sym2 V)) = tracks (L : Multiset (Token V)) := by
  have hreal : ∀ t ∈ L, ∃ z, t.2 = some z := fun t ht => (hr t ht).imp fun _ h => h.1
  have hf := firsts hk
  refine ⟨?_, beads_edges _ _ _ hk hreal⟩
  have hdj : Disjoint ((x::xs : List V) : Multiset V) (L.filterMap Prod.snd : Multiset V) := by
    apply Multiset.disjoint_left.mpr
    intro v hv hcol
    obtain ⟨t,ht,he⟩ := List.mem_filterMap.mp hcol
    obtain ⟨z,hz,hn⟩ := hr t ht
    have := Option.some.inj (he.symm.trans hz); subst z
    exact hn (hp.2.1 v hv)
  have hnd : (beads x L).Nodup := Multiset.coe_nodup.mp (by
    rw [beads_vertices x L hreal, hf]
    exact Multiset.nodup_add.mpr ⟨hp.1, hd, hdj⟩)
  have hlen1 : L.length = (x::xs).length := by simpa using congrArg List.length hf
  have hlen := beads_len x L
  have hh := (beads_head x L).trans (congrArg (fun l => l.headD x) hf)
  have htwo := hp.2.2.resolve_left (by simp)
  cases h : beads x L with
  | nil => rw [h] at hlen; change 0 = 2 * L.length at hlen; omega
  | cons y ys =>
    rw [h] at hh hlen hnd
    have hy : y = x := hh
    subst y
    exact ⟨x,ys,rfl,hnd,by simp only [List.length_cons] at hlen; omega⟩

/-- Account for one template, including the empty word. -/
theorem render {A : Finset V} {l : List V} (hp : Pattern A l)
    (L : List (Token V)) (hk : L.map Prod.fst = slots l) (hd : (L.filterMap Prod.snd).Nodup)
    (hc : ∀ t ∈ L, ∀ z, t.2 = some z → z ∉ A) :
    ∃ D : Multiset (List V), feet D = tracks (L : Multiset (Token V)) ∧ (∀ p ∈ D, good p) ∧
      D.card ≤ 1 + 2 * A.card * missing (L : Multiset (Token V)) := by
  classical
  have hlen : L.length = l.length := by simpa using congrArg List.length hk
  by_cases hm : ∃ t ∈ L, t.2 = none
  · obtain ⟨t,ht,he⟩ := hm
    have hpos : 0 < missing (L : Multiset (Token V)) :=
      Multiset.card_pos_iff_exists_mem.mpr ⟨t, Multiset.mem_filter.mpr ⟨ht,he⟩⟩
    obtain ⟨D,heD,hg,hcard⟩ := singles (tracks (L : Multiset (Token V)))
    have hle : D.card ≤ 2 * A.card := by
      rw [hcard]; exact (tracks_card_le _).trans (Nat.mul_le_mul_left _ (hlen.le.trans hp.length_le))
    exact ⟨D,heD,hg,hle.trans ((Nat.le_mul_of_pos_right _ hpos).trans (Nat.le_add_left ..))⟩
  · push Not at hm
    cases l with
    | nil => have : L = [] := List.length_eq_zero_iff.mp hlen; subst L
             exact ⟨0, rfl, by simp, Nat.zero_le _⟩
    | cons x xs =>
      have hr (t : Token V) (ht : t ∈ L) : ∃ z, t.2 = some z ∧ z ∉ A := by
        cases h : t.2 with
        | none => exact (hm t ht h).elim
        | some z => exact ⟨z,rfl,hc t ht z h⟩
      obtain ⟨hcy,he⟩ := all_real_cycle hp L hk hd hr
      refine ⟨{beads x L ++ [x]}, ?_, ?_, by simp⟩
      · simpa only [feet, Multiset.singleton_bind] using he
      · intro p hm
        obtain rfl := Multiset.mem_singleton.mp hm
        exact Or.inr hcy

end EG184.CoverPacking
