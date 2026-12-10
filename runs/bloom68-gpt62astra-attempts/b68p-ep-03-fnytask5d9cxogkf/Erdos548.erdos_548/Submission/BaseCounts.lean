import Submission.Configuration

/-! # Counts of configurations on one vertex and one edge -/

namespace Erdos548.Count

variable {R V : Type*}

/-- All the orderings of a finset, as lists in the ambient type. -/
private def words (s : Finset V) : Finset (List V) :=
  ⟨s.val.lists, Multiset.lists_nodup_finset s⟩

private theorem mem_words {s : Finset V} {l : List V} :
    l ∈ words s ↔ (l : Multiset V) = s.val := by
  change l ∈ s.val.lists ↔ _
  rw [Multiset.mem_lists_iff, Multiset.quot_mk_to_coe]
  exact eq_comm

private theorem card_words (s : Finset V) : Nat.card ↥(words s) = s.card.factorial := by
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_def]
  change s.val.lists.card = _
  rw [← s.coe_toList, Multiset.lists_coe, Multiset.coe_card, List.length_permutations,
    Finset.length_toList]

private theorem nodup_of_mem_words {s : Finset V} {l : List V} (h : l ∈ words s) : l.Nodup := by
  apply Multiset.coe_nodup.mp
  rw [mem_words.mp h]
  exact s.nodup

variable [Fintype R] [Fintype V] [Inhabited V]

private theorem zero_bins {T : SimpleGraph R} {G : SimpleGraph V} {S : Finset R} {two : Bool}
    (c : Config T G S (fun _ => 0) two) (i : R) : c.bins i = [] :=
  List.eq_nil_of_length_eq_zero (c.lengths i)

private theorem zero_full {T : SimpleGraph R} {G : SimpleGraph V} {S : Finset R} {two : Bool}
    (c : Config T G S (fun _ => 0) two) :
    S.val.map c.img + (c.free : Multiset V) + (c.rest : Multiset V) = Finset.univ.val := by
  simpa [zero_bins] using c.full

private theorem zero_ext {T : SimpleGraph R} {G : SimpleGraph V} {S : Finset R} {two : Bool}
    {c c' : Config T G S (fun _ => 0) two} (hi : ∀ i ∈ S, c.img i = c'.img i)
    (hf : c.free = c'.free) (hr : c.rest = c'.rest) : c = c' := by
  apply Config.ext ?_ ?_ hf hr
  · funext i
    by_cases h : i ∈ S
    · exact hi i h
    · rw [c.inactive i h, c'.inactive i h]
  · funext i
    rw [zero_bins, zero_bins]

private def singletonWord {T : SimpleGraph R} {G : SimpleGraph V} {r : R}
    (c : Config T G {r} (fun _ => 0) false) : ↥(words (Finset.univ : Finset V)) :=
  ⟨c.img r :: c.free, mem_words.mpr (by simpa [c.closed rfl] using zero_full c)⟩

variable [DecidableEq R]

/-- The head of the ordering is the occupied vertex, and the tail is the free list. -/
theorem card_singleton (T : SimpleGraph R) (G : SimpleGraph V) (r : R) :
    Nat.card (Config T G {r} (fun _ => 0) false) = (Fintype.card V).factorial := by
  have hb : Function.Bijective (singletonWord (T := T) (G := G) (r := r)) := by
    constructor
    · intro c c' h
      obtain ⟨hi, hf⟩ := List.cons.inj (congrArg Subtype.val h)
      apply zero_ext ?_ hf ((c.closed rfl).trans (c'.closed rfl).symm)
      simpa using hi
    · rintro ⟨l, hl⟩
      have hd : default ∈ l := by
        rw [← Multiset.mem_coe, mem_words.mp hl]
        exact Finset.mem_univ _
      cases l with
      | nil => cases hd
      | cons a l =>
        let c : Config T G {r} (fun _ => 0) false := {
          img := fun i => if i = r then a else default
          bins := fun _ => []
          free := l
          rest := []
          inactive := by simp_all
          lengths := by simp
          closed := by simp
          adj := by simp
          avoid := by simp
          full := by simpa using mem_words.mp hl }
        exact ⟨c, Subtype.ext (by simp [singletonWord, c])⟩
  rw [Nat.card_congr (Equiv.ofBijective _ hb), card_words, Finset.card_univ]

omit [Fintype R] [Inhabited V] in
private theorem mem_edge_words [DecidableEq V] {r x : R} (hxr : x ≠ r) (f : R → V)
    (u v : List V) :
    u ++ f x :: v ∈ words (Finset.univ.erase (f r)) ↔
      (insert x {r} : Finset R).val.map f + (u : Multiset V) + (v : Multiset V) =
        Finset.univ.val := by
  have hx : x ∉ ({r} : Finset R) := by simpa using hxr
  have hr : f r ∈ (Finset.univ : Finset V).val := Finset.mem_univ _
  rw [mem_words, Finset.erase_val, ← Multiset.cons_inj_right (f r), Multiset.cons_erase hr,
    Finset.insert_val_of_notMem hx, Multiset.map_cons, Finset.singleton_val, Multiset.map_singleton]
  simp only [← Multiset.coe_add, ← Multiset.cons_coe, ← Multiset.singleton_add]
  apply iff_of_eq
  ac_rfl

private def edgeWord [DecidableEq V] {T : SimpleGraph R} {G : SimpleGraph V} {r x : R}
    (hxr : x ≠ r) (ha : T.Adj x r) (c : Config T G (insert x {r}) (fun _ => 0) true) :
    (d : G.Dart) × ↥(words (Finset.univ.erase d.fst)) :=
  let d : G.Dart := ⟨(c.img r, c.img x), c.adj r (by simp) x (by simp) ha.symm⟩
  ⟨d, ⟨c.free ++ c.img x :: c.rest, (mem_edge_words hxr c.img c.free c.rest).mpr (zero_full c)⟩⟩

/-- Over each oriented edge the remaining word contains the second endpoint exactly once;
its position separates the free list from the reserve. -/
theorem card_edge (T : SimpleGraph R) (G : SimpleGraph V) (r x : R) (hxr : x ≠ r)
    (ha : T.Adj x r) : Nat.card (Config T G (insert x {r}) (fun _ => 0) true) =
      Nat.card G.Dart * (Fintype.card V - 1).factorial := by
  classical
  have hb : Function.Bijective (edgeWord (G := G) hxr ha) := by
    constructor
    · intro c c' h
      have hr : c.img r = c'.img r := congrArg (fun z => z.1.fst) h
      have hx : c.img x = c'.img x := congrArg (fun z => z.1.snd) h
      have hw : c.free ++ c.img x :: c.rest = c'.free ++ c'.img x :: c'.rest :=
        congrArg (fun z => z.2.val) h
      have hnd : (c.free ++ c.img x :: c.rest).Nodup :=
        nodup_of_mem_words (edgeWord hxr ha c).2.property
      have hn := (List.nodup_cons.mp (List.nodup_middle.mp hnd)).1
      rw [← hx] at hw
      have parts := (List.append_cons_inj_of_notMem
        (fun hm => hn (List.mem_append_left _ hm))
        (fun hm => hn (List.mem_append_right _ hm))).mp hw
      apply zero_ext ?_ parts.1 parts.2.2
      intro i hi
      rcases Finset.mem_insert.mp hi with h | h
      · simpa only [h] using hx
      · simpa only [Finset.mem_singleton.mp h] using hr
    · rintro ⟨d, l, hl⟩
      have hm : d.snd ∈ l := by
        rw [← Multiset.mem_coe, mem_words.mp hl, Finset.mem_val]
        exact Finset.mem_erase.mpr ⟨d.snd_ne_fst, Finset.mem_univ _⟩
      obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp hm
      let f : R → V := fun i => if i = r then d.fst else if i = x then d.snd else default
      have hfr : f r = d.fst := by simp [f]
      have hfx : f x = d.snd := by simp [f, hxr]
      let c : Config T G (insert x {r}) (fun _ => 0) true := {
        img := f
        bins := fun _ => []
        free := u
        rest := v
        inactive := by
          intro i hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          simp [f, hi.1, hi.2]
        lengths := by simp
        closed := by simp
        adj := by
          intro i hi j hj hij
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
          · exact (T.irrefl hij).elim
          · simpa only [hfx, hfr] using d.adj.symm
          · simpa only [hfr, hfx] using d.adj
          · exact (T.irrefl hij).elim
        avoid := by simp
        full := by
          simpa using (mem_edge_words hxr f u v).mp (by simpa only [hfx, hfr] using hl) }
      refine ⟨c, Sigma.subtype_ext ?_ ?_⟩
      · apply SimpleGraph.Dart.ext
        exact Prod.ext hfr hfx
      · change u ++ f x :: v = u ++ d.snd :: v
        rw [hfx]
  rw [Nat.card_congr (Equiv.ofBijective _ hb), Nat.card_sigma]
  simp_rw [card_words, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  simp [Nat.card_eq_fintype_card]

end Erdos548.Count
