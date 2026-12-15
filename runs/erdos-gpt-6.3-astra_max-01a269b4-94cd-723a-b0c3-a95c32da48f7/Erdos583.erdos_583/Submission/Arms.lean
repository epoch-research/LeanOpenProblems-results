import Submission.Packing

/-!
Split all paths at a fixed vertex `y`. Each nonempty arm at `y` gives an arc
`(a,z)` from the other endpoint `a` of the arm to the neighbor `z` of `y`.
Reversing any arm interchanges those two vertices and exchanges just the spoke.
-/

namespace Erdos583
variable {V : Type*} {a b x y z w : V} {L M : List V} {n : ℕ}
  {E F : Multiset (Sym2 V)} {t r f : Multiset V} {A : Multiset (V × V)} {k : Multiset ℕ}

theorem Line.join (h : Line z a L) (h' : Line w b M) (hs : (L.reverse ++ y :: M).Nodup) :
    Line a b (L.reverse ++ y :: M) := by
  refine ⟨hs, ?_, ?_⟩
  · simp [List.head?_append, h.reverse.fst]
  · rw [List.getLast?_append_cons, (h'.prepend (List.nodup_cons.mp
      (List.nodup_append.mp hs).2.1).1).lst]

theorem Line.links_join (h : Line z a L) (h' : Line w b M) (y : V) :
    links (L.reverse ++ y :: M) = s(y,z) ::ₘ s(y,w) ::ₘ (links L + links M) := by
  rw [Erdos583.links_join, h.reverse.links_snoc, h'.links_prepend, links_reverse,
    Multiset.cons_add, Multiset.add_cons]

theorem Marked.pack (h : Marked y n E t) : Pack E t := by
  obtain ⟨_,_,_,_,hp,_,rfl,rfl,hr⟩ := h
  exact hr.step hp

theorem Marked.step (h : Marked y n E t) (p : Line a b L) :
    Marked y n (links L + E) (a ::ₘ b ::ₘ t) := by
  obtain ⟨_,_,_,_,hp,hl,rfl,rfl,hr⟩ := h
  exact ⟨_,_,_,_,hp,hl,add_left_comm _ _ _, by simp only [← Multiset.singleton_add]; ac_rfl,
    hr.step p⟩

/-- Besides the edges `E` and ends `t` we record the arcs `A`, the two ends of
every path omitting `y` in `f`, and the sizes of paths with an end at `y` in `k`. -/
inductive Arms (y : V) : Multiset (Sym2 V) → Multiset V → Multiset (V × V) →
    Multiset V → Multiset ℕ → Prop where
  | empty : Arms y 0 0 0 0 0
  | away {E t A f k a b L : _} (h : Line a b L) (hs : y ∉ L) (rest : Arms y E t A f k) :
      Arms y (links L + E) (a ::ₘ b ::ₘ t) A (a ::ₘ b ::ₘ f) k
  | point {E t A f k : _} (rest : Arms y E t A f k) :
      Arms y E (y ::ₘ y ::ₘ t) A f (1 ::ₘ k)
  | tip {E t A f k z a L : _} (h : Line z a L) (hs : y ∉ L) (rest : Arms y E t A f k) :
      Arms y (s(y,z) ::ₘ (links L + E)) (y ::ₘ a ::ₘ t) ((a,z) ::ₘ A) f ((L.length+1) ::ₘ k)
  | pass {E t A f k z w a b L M : _} (h : Line z a L) (h' : Line w b M)
      (hs : (L.reverse ++ y :: M).Nodup) (rest : Arms y E t A f k) :
      Arms y (s(y,z) ::ₘ s(y,w) ::ₘ (links L + links M + E)) (a ::ₘ b ::ₘ t)
        ((a,z) ::ₘ (b,w) ::ₘ A) f k

namespace Arms

theorem pack (d : Arms y E t A f k) : Pack E t := by
  induction d with
  | empty => exact .nil
  | away h _ _ ih => exact ih.step h
  | point _ ih => exact ih.point y
  | tip h hs _ ih => simpa only [h.links_prepend, Multiset.cons_add] using ih.step (h.prepend hs)
  | pass h h' hs _ ih =>
    simpa only [h.links_join h', Multiset.cons_add] using ih.step (h.join h' hs)

theorem mark (d : Arms y E t A f k) (hn : n ∈ k) : Marked y n E t := by
  induction d with
  | empty => simp at hn
  | away h _ _ ih => exact (ih hn).step h
  | point rest ih =>
    rcases Multiset.mem_cons.mp hn with rfl|hn
    · exact ⟨_, _, _, _, Line.point y, rfl, by simp, rfl, rest.pack⟩
    · simpa using (ih hn).step (Line.point y)
  | tip h hs rest ih =>
    rcases Multiset.mem_cons.mp hn with rfl|hn
    · exact ⟨_, _, _, _, h.prepend hs, rfl, by rw [h.links_prepend, Multiset.cons_add],
        rfl, rest.pack⟩
    · simpa only [h.links_prepend, Multiset.cons_add] using (ih hn).step (h.prepend hs)
  | pass h h' hs _ ih =>
    simpa only [h.links_join h', Multiset.cons_add] using (ih hn).step (h.join h' hs)

theorem addTip (d : Arms y E t A f k) (p : Line y a L) :
    ∃ A' f' k', Arms y (links L + E) (y ::ₘ a ::ₘ t) A' f' k' ∧ L.length ∈ k' := by
  obtain ⟨K,rfl⟩ := List.head?_eq_some_iff.mp p.fst
  cases K with
  | nil =>
    have : y = a := Option.some.inj p.lst
    subst a
    exact ⟨_,_,_,by simpa using d.point, Multiset.mem_cons_self _ _⟩
  | cons z L =>
    obtain ⟨hs,hnd⟩ := List.nodup_cons.mp p.nd
    have q : Line z a (z :: L) := ⟨hnd, rfl, List.getLast?_cons_cons.symm.trans p.lst⟩
    rw [q.links_prepend, Multiset.cons_add]
    exact ⟨_,_,_,d.tip q hs, Multiset.mem_cons_self _ _⟩

theorem addPath (d : Arms y E t A f k) (p : Line a b L) :
    ∃ A' f' k', Arms y (links L + E) (a ::ₘ b ::ₘ t) A' f' k' := by
  by_cases hy : y ∈ L
  · obtain ⟨K,M,rfl⟩ := List.mem_iff_append.mp hy
    by_cases hk : K = []
    · subst K
      have hay : y = a := Option.some.inj p.fst
      subst a
      obtain ⟨_,_,_,d',_⟩ := d.addTip p
      exact ⟨_,_,_,d'⟩
    by_cases hm : M = []
    · subst M
      have hyb : y = b := by simpa using p.lst
      subst b
      obtain ⟨A',f',k',d',_⟩ := d.addTip p.reverse
      rw [links_reverse, Multiset.cons_swap] at d'
      exact ⟨_,_,_,d'⟩
    obtain ⟨w,M',rfl⟩ := List.exists_cons_of_ne_nil hm
    let z := K.getLast hk
    obtain ⟨hd1,hd2,_⟩ := List.nodup_append.mp p.nd
    have ha : K.head? = some a := by
      obtain ⟨u,K',hEq⟩ := List.exists_cons_of_ne_nil hk
      simpa [hEq] using p.fst
    have hb : (w::M').getLast? = some b := by simpa using p.lst
    have h : Line a z K := ⟨hd1,ha,List.getLast?_eq_some_getLast hk⟩
    have h' : Line w b (w::M') := ⟨(List.nodup_cons.mp hd2).2, rfl, hb⟩
    have hs : (K.reverse.reverse ++ y :: w :: M').Nodup := by simpa using p.nd
    have d' := d.pass h.reverse h' hs
    rw [← Multiset.cons_add, ← Multiset.cons_add, ← h.reverse.links_join h',
      List.reverse_reverse] at d'
    exact ⟨_,_,_,d'⟩
  · exact ⟨_,_,_,d.away p hy⟩

end Arms

theorem Pack.arms (y : V) (d : Pack E t) : ∃ A f k, Arms y E t A f k := by
  induction d with
  | nil => exact ⟨_,_,_,.empty⟩
  | step p _ ih =>
    obtain ⟨_,_,_,d'⟩ := ih
    exact d'.addPath p

theorem Marked.arms (d : Marked y n E t) : ∃ A f k, Arms y E t A f k ∧ n ∈ k := by
  obtain ⟨b,L,F,r,p,rfl,rfl,rfl,rest⟩ := d
  obtain ⟨_,_,_,d'⟩ := rest.arms y
  exact d'.addTip p

namespace Arms

/-- Pivot at `y` using the arm with end `x` and spoke `yz`. -/
theorem pivot (d : Arms y E t A f k) (ha : (x,z) ∈ A) :
    ∃ F r B, E = s(y,z) ::ₘ F ∧ t = x ::ₘ r ∧ A = (x,z) ::ₘ B ∧
      Arms y (s(y,x) ::ₘ F) (z ::ₘ r) ((z,x) ::ₘ B) f k := by
  induction d with
  | empty => simp at ha
  | @away E t A f k a b L h hs rest ih =>
    obtain ⟨F,r,B,rfl,rfl,rfl,h'⟩ := ih ha
    refine ⟨links L + F,a ::ₘ b ::ₘ r,B, Multiset.add_cons _ _ _, ?_, rfl, ?_⟩
    · simp only [← Multiset.singleton_add]; ac_rfl
    · convert h'.away h hs using 1
      · rw [Multiset.add_cons]
      · simp only [← Multiset.singleton_add]; ac_rfl
  | point _ ih =>
    obtain ⟨F,r,B,rfl,rfl,rfl,h'⟩ := ih ha
    refine ⟨F,y ::ₘ y ::ₘ r,B,rfl,?_,rfl,?_⟩
    · simp only [← Multiset.singleton_add]; ac_rfl
    · convert h'.point using 1
      simp only [← Multiset.singleton_add]; ac_rfl
  | @tip E t A f k w a L h hs rest ih =>
    rcases Multiset.mem_cons.mp ha with ha|ha
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
      refine ⟨links L + E, y ::ₘ t, A, rfl, Multiset.cons_swap _ _ _, rfl, ?_⟩
      rw [Multiset.cons_swap z y]
      simpa [links_reverse] using rest.tip h.reverse (by simpa using hs)
    · obtain ⟨F,r,B,rfl,rfl,rfl,h'⟩ := ih ha
      refine ⟨s(y,w) ::ₘ (links L + F), y ::ₘ a ::ₘ r, (a,w) ::ₘ B, ?_, ?_,
        Multiset.cons_swap _ _ _, ?_⟩
      · rw [Multiset.add_cons, Multiset.cons_swap]
      · simp only [← Multiset.singleton_add]; ac_rfl
      · convert h'.tip h hs using 1
        · rw [Multiset.add_cons, Multiset.cons_swap]
        · simp only [← Multiset.singleton_add]; ac_rfl
        · exact Multiset.cons_swap _ _ _
  | @pass E t A f k u v a b L M h h' hs rest ih =>
    simp only [Multiset.mem_cons] at ha
    rcases ha with ha|ha|ha
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
      refine ⟨_, _, _, rfl, rfl, rfl, ?_⟩
      have hl : (L.reverse.reverse ++ y :: M).Nodup := by
        simpa only [List.nodup_append', List.nodup_reverse, List.disjoint_reverse_left] using hs
      simpa [links_reverse] using rest.pass h.reverse h' hl
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj ha
      refine ⟨_, _, _, Multiset.cons_swap _ _ _, Multiset.cons_swap _ _ _,
        Multiset.cons_swap _ _ _, ?_⟩
      rw [Multiset.cons_swap s(y,x), Multiset.cons_swap z, Multiset.cons_swap (z,x)]
      have hm : (L.reverse ++ y :: M.reverse).Nodup := by
        simpa only [List.nodup_append, List.nodup_cons, List.nodup_reverse, List.mem_cons,
          List.mem_reverse] using hs
      simpa [links_reverse] using rest.pass h h'.reverse hm
    · obtain ⟨F,r,B,rfl,rfl,rfl,hd⟩ := ih ha
      refine ⟨s(y,u) ::ₘ s(y,v) ::ₘ (links L + links M + F), a ::ₘ b ::ₘ r,
        (a,u) ::ₘ (b,v) ::ₘ B, ?_, ?_, ?_, ?_⟩
      · simp only [← Multiset.singleton_add]; ac_rfl
      · simp only [← Multiset.singleton_add]; ac_rfl
      · simp only [← Multiset.singleton_add]; ac_rfl
      · convert hd.pass h h' hs using 1 <;> simp only [← Multiset.singleton_add] <;> ac_rfl

/-- An end on a path missing `y` can be extended; old paths ending at `y` are preserved. -/
theorem escape (d : Arms y E t A f k) (ha : x ∈ f) :
    ∃ r A' f' k', t = x ::ₘ r ∧ Arms y (s(y,x) ::ₘ E) (y ::ₘ r) A' f' k' ∧ k ⊆ k' := by
  induction d with
  | empty => simp at ha
  | @away E t A f k a b L h hs rest ih =>
    simp only [Multiset.mem_cons] at ha
    rcases ha with rfl|rfl|ha
    · exact ⟨_,_,_,_,rfl,rest.tip h hs, Multiset.subset_cons _ _⟩
    · refine ⟨_,(a,x) ::ₘ A,f,_, Multiset.cons_swap _ _ _, ?_, Multiset.subset_cons _ L.length.succ⟩
      simpa [links_reverse] using rest.tip h.reverse (by simpa using hs)
    · obtain ⟨r,A',f',k',rfl,h',hsub⟩ := ih ha
      refine ⟨a ::ₘ b ::ₘ r, A', a ::ₘ b ::ₘ f', k', ?_, ?_, hsub⟩
      · simp only [← Multiset.singleton_add]; ac_rfl
      · convert h'.away h hs using 1 <;> simp only [← Multiset.singleton_add] <;> ac_rfl
  | point _ ih =>
    obtain ⟨r,A',f',k',rfl,h',hsub⟩ := ih ha
    refine ⟨_,_,_,_, ?_, h'.point, ?_⟩
    · simp only [← Multiset.singleton_add]; ac_rfl
    · exact Multiset.cons_subset_cons hsub
  | @tip E t A f k w a L h hs rest ih =>
    obtain ⟨r,A',f',k',rfl,h',hsub⟩ := ih ha
    refine ⟨y ::ₘ a ::ₘ r,(a,w) ::ₘ A',f',_ ,?_,?_, Multiset.cons_subset_cons hsub⟩
    · simp only [← Multiset.singleton_add]; ac_rfl
    · convert h'.tip h hs using 1 <;> simp only [← Multiset.singleton_add] <;> ac_rfl
  | @pass E t A f k u v a b L M h h' hs rest ih =>
    obtain ⟨r,A',f',k',rfl,hd,hsub⟩ := ih ha
    refine ⟨a ::ₘ b ::ₘ r,(a,u) ::ₘ (b,v) ::ₘ A',f',k',?_,?_,hsub⟩
    · simp only [← Multiset.singleton_add]; ac_rfl
    · convert hd.pass h h' hs using 1 <;> simp only [← Multiset.singleton_add] <;> ac_rfl

end Arms
end Erdos583
