import Submission.RotationPaths

/-! # A cycle containing all attainable ends

Cut the original path at the first vertex adjacent to an attainable end.
Rotations preserve the prefix through the cut, and the complementary suffix
from the cut vertex can be closed in a suitable reachable path.
-/

namespace EG.Rotation

variable {V : Type*}

private theorem split_first (T : V → Prop) (p : List V) (h : ∃ x ∈ p, T x) :
    ∃ (d : List V) (j : V) (t : List V), p = d ++ j :: t ∧ T j ∧ ∀ a ∈ d, ¬T a := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    by_cases ha : T a
    · exact ⟨[], a, p, rfl, ha, by simp⟩
    obtain ⟨b, hb, hT⟩ := h
    have hb' := (List.mem_cons.mp hb).resolve_left (fun e => ha (e ▸ hT))
    obtain ⟨d, j, t, hd, hj, hno⟩ := ih ⟨b, hb', hT⟩
    refine ⟨a :: d, j, t, congrArg (a :: ·) hd, hj, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact hno x hx

/-- If the pivot `x` is not in `d`, it cannot cut the prefix `d ++ [j]`
short: it is at `j` or later. -/
private theorem prefix_cut {d l t : List V} {j x : V}
    (h : (d ++ [j]).IsPrefix (l ++ x :: t)) (hn : x ∉ d) :
    (d ++ [j]).IsPrefix (l ++ [x]) := by
  induction d generalizing l with
  | nil => cases l <;> simpa using h
  | cons a d ih =>
    cases l with
    | nil =>
      have he : a = x := (List.cons_prefix_cons.mp h).1
      exact (hn (List.mem_cons.mpr (Or.inl he.symm))).elim
    | cons b l =>
      obtain ⟨hab, ht⟩ := List.cons_prefix_cons.mp h
      exact List.cons_prefix_cons.mpr ⟨hab, ih ht (fun hxd => hn (List.mem_cons_of_mem _ hxd))⟩

variable {U : Finset V} {E : ES V} {p q : List V} {v y : V}

theorem Reach.fixed_prefix {d : List V} {j : V} (h : Reach E p v q y)
    (hpre : (d ++ [j]).IsPrefix p) (hno : ∀ a ∈ d, ¬∃ b ∈ ends E p v, Adj E a b) :
    (d ++ [j]).IsPrefix q := by
  induction h with
  | base => exact hpre
  | @turn l t x z y prev edge ih =>
    have hx : x ∉ d := fun hx => hno x hx ⟨y, prev.end_mem, edge⟩
    exact (prefix_cut ih hx).trans ⟨y :: t.reverse, by simp⟩

variable [DecidableEq V]

private theorem chain_links {l : List V} (h : l.IsChain (Adj E)) : (links l).toFinset ⊆ E := by
  induction h with
  | nil => simp [links]
  | singleton x => simp [links]
  | cons_cons e h ih => simpa only [links, List.toFinset_cons] using Finset.insert_subset e ih

theorem attainable_cycle (hp : Longest U E p v) (hG : Good U E)
    (hm : ∀ a ∈ U, 2 ≤ (nb U E a).card) :
    ∃ w : List V, ends E p v ⊆ w.toFinset ∧ w.Nodup ∧ 3 ≤ w.length ∧ (ring w).toFinset ⊆ E := by
  let A := ends E p v
  let T (x : V) := ∃ y ∈ A, Adj E x y
  have hv : v ∈ A := (Reach.base (E := E) (p := p) (v := v)).end_mem
  have hdeg := hm v (hp.path.supported _ (by simp))
  have hnb (x : V) (hx : x ∈ nb U E v) : x ∈ p ∧ T x := by
    have e := (Finset.mem_filter.mp hx).2
    exact ⟨hp.mem_init hG e, v, hv, adj_symm e⟩
  have hsome : ∃ x ∈ p, T x := by
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < (nb U E v).card by omega)
    exact ⟨x, hnb x hx⟩
  obtain ⟨d, j, t, hpEq, hj, hclear⟩ := split_first T p hsome
  -- The original end has two distinct neighbors after deleting the prefix `d`.
  have hsize : 2 ≤ (j :: t).length := by
    have hi : nb U E v ⊆ (j :: t).toFinset := by
      intro x hx
      obtain ⟨hin, ht⟩ := hnb x hx
      rw [hpEq, List.mem_append] at hin
      exact List.mem_toFinset.mpr (hin.resolve_left (fun hh => hclear _ hh ht))
    exact hdeg.trans ((Finset.card_le_card hi).trans (List.toFinset_card_le _))
  have hfix {q : List V} {y : V} (r : Reach E p v q y) : (d ++ [j]).IsPrefix q :=
    r.fixed_prefix ⟨t, by simp [hpEq]⟩ hclear
  obtain ⟨y, hy, hjy⟩ := hj
  obtain ⟨q, r⟩ := mem_ends.mp hy
  obtain ⟨k, hqEq⟩ := hfix r
  have eqQ : q = d ++ j :: k := by simpa using hqEq.symm
  let w := (j :: k) ++ [y]
  have hfull : q ++ [y] = d ++ w := by simp [eqQ, w]
  have hpath := (r.longest hp).path
  rw [hfull] at hpath
  have hlong : 3 ≤ w.length := by
    have hlen := r.perm.length_eq
    simp only [eqQ, hpEq, List.length_append, List.length_cons] at hlen
    simp only [List.length_cons] at hsize
    simp only [w, List.length_cons, List.length_append]
    omega
  have hchain : w.IsChain (Adj E) := hpath.chain.right_of_append
  have hedge : (ring w).toFinset ⊆ E := by
    change (links (((j :: k) ++ [y]) ++ [j])).toFinset ⊆ E
    apply chain_links
    simpa only [List.append_assoc, List.singleton_append] using
      (List.isChain_append_cons_cons.mpr ⟨hchain, adj_symm hjy, List.isChain_singleton j⟩)
  refine ⟨w, ?_, (List.nodup_append.mp hpath.nodup).2.1, hlong, hedge⟩
  intro z hz
  obtain ⟨q', r'⟩ := mem_ends.mp hz
  have hzp : z ∈ p ++ [v] := r'.perm.mem_iff.mp (by simp)
  have hzw : z ∈ d ++ w := by rw [← hfull]; exact r.perm.mem_iff.mpr hzp
  have hznd : z ∉ d := by
    intro hd
    have hzq : z ∈ q' := (hfix r').subset (List.mem_append_left [j] hd)
    exact (List.nodup_append.mp (r'.longest hp).path.nodup).2.2 z hzq z (by simp) rfl
  exact List.mem_toFinset.mpr ((List.mem_append.mp hzw).resolve_left hznd)

end EG.Rotation
