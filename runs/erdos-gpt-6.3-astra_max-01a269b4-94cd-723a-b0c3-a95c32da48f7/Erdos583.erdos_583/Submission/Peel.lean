import Submission.Star

/-!
## Removing stars in the graph on the even-degree vertices

Here a vertex of odd degree refers to its degree **within** the current
set of even-degree vertices. Its closed neighborhood can be removed if
it is a leaf, or all its neighbors have degree at most three. In the
second case, the center is guaranteed an end when we remove the star;
together with the gains on the inward steps this gives two units of
slack to pay for the other even neighbors on every outward step.
-/

namespace Erdos583
open SimpleGraph
variable {V : Type*} [Fintype V] [DecidableEq V]
  {E F : Multiset (Sym2 V)} {y : V}

/-- Delete a vertex and its neighbors, repeating until no edges remain. -/
inductive Peelable (R : V → V → Prop) [DecidableRel R] : Finset V → Prop where
  | free {U : Finset V} (h : ∀ a ∈ U, ∀ b ∈ U, ¬ R a b) : Peelable R U
  | peel {U : Finset V} (y : V) (hy : y ∈ U)
      (ho : (U.filter (R y)).card % 2 = 1)
      (hl : (U.filter (R y)).card = 1 ∨ ∀ x ∈ U.filter (R y), (U.filter (R x)).card ≤ 3)
      (rest : Peelable R (U \ insert y (U.filter (R y)))) : Peelable R U

theorem Simple.takeStar (_hd : Simple F) (y : V) :
    ∃ E, F = star y (evenNbr F y) + E := by
  apply Multiset.le_iff_exists_add.mp
  have hi : Function.Injective (fun z : V => s(y,z)) := by
    intro z w h
    rcases Sym2.eq_iff.mp h with h|h
    · exact h.2
    · exact h.2.trans h.1
  apply (Multiset.le_iff_subset (Multiset.Nodup.map hi (evenNbr F y).nodup)).mpr
  intro e he
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp he
  exact ((mem_evenNbr x y).mp hx).1

omit [Fintype V] [DecidableEq V] in
theorem star_edge {x z : V} {S : Finset V} (h : s(x,z) ∈ star y S) : x = y ∨ z = y := by
  obtain ⟨w,_,hw⟩ := Multiset.mem_map.mp h
  rcases Sym2.eq_iff.mp hw with h|h
  · exact .inl h.1.symm
  · exact .inr h.1.symm

theorem no_old_spoke (hd : Simple F) (hf : F = star y (evenNbr F y) + E)
    (x : V) (hx : s(y,x) ∈ E) : x ∉ evenNbr F y := by
  have h := hd.1
  rw [hf] at h
  exact fun h' => Multiset.disjoint_left.mp (Multiset.nodup_add.mp h).2.2 (star_mem _ _ h') hx

theorem new_even (_hd : Simple F) (hf : F = star y (evenNbr F y) + E)
    (z : V) (hze : deg E z % 2 = 0) : z = y ∨ deg F z % 2 = 0 ∧ z ∉ evenNbr F y := by
  by_cases h : z = y
  · exact .inl h
  right
  have eq : deg F z = deg E z + if z ∈ evenNbr F y then 1 else 0 := by
    conv_lhs => rw [hf, deg_star, if_neg h]
  by_cases hm : z ∈ evenNbr F y
  · have := ((mem_evenNbr _ _).mp hm).2
    rw [if_pos hm] at eq
    omega
  · rw [if_neg hm] at eq
    exact ⟨by omega,hm⟩

/-- No edge has two even-degree ends. Isolated vertices are allowed. -/
theorem Pack.independent (hd : Simple F)
    (h : ∀ x z : V, deg F x % 2 = 0 → deg F z % 2 = 0 → s(x,z) ∉ F) :
    ∃ t, Pack F t ∧ t.card ≤ Fintype.card V := by
  induction hn : F.card using Nat.strong_induction_on generalizing F with
  | h n ih =>
    by_cases hs : ∃ y, (evenNbr F y).Nonempty
    · obtain ⟨y,hy⟩ := hs
      obtain ⟨E,hf⟩ := hd.takeStar y
      have hd' := hd
      conv at hd' => rw [hf]
      have sub : E ⊆ F := by rw [hf]; exact fun _ he => Multiset.mem_add.mpr (.inr he)
      have he' : ∀ x, deg E x % 2 = 0 → s(y,x) ∉ E := by
        intro x hx hx'
        rcases new_even hd hf x hx with h1|h1
        · subst x; exact hd'.right.2 _ hx'
        · exact h1.2 ((mem_evenNbr x y).mpr ⟨sub hx',h1.1⟩)
      have hind : ∀ x z : V, deg E x % 2 = 0 → deg E z % 2 = 0 → s(x,z) ∉ E := by
        intro x z hx hz hxz
        rcases new_even hd hf x hx with h1|h1
        · subst x; exact he' z hz hxz
        rcases new_even hd hf z hz with h2|h2
        · subst z; exact he' x hx (Sym2.eq_swap ▸ hxz)
        exact h x z h1.1 h2.1 (sub hxz)
      have hlt : E.card < n := by
        rw [← hn]
        conv_rhs => rw [hf, Multiset.card_add, star, Multiset.card_map]
        exact Nat.lt_add_of_pos_left (Finset.card_pos.mpr hy)
      obtain ⟨t,d,ht⟩ := ih _ hlt hd'.right hind rfl
      have he (x : V) (hx : x ∈ evenNbr F y) : evenNbr F x = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro z hz
        exact h x z ((mem_evenNbr _ _).mp hx).2 ((mem_evenNbr _ _).mp hz).2
          ((mem_evenNbr _ _).mp hz).1
      obtain ⟨r,d',hr⟩ := d.fill hd hf (Finset.Subset.refl _) 0
        (fun x hx => by simp [he x hx]) (.inr ⟨by omega,fun i _ _ => by omega⟩)
      exact ⟨_,d',hr ▸ ht⟩
    · let s (v : V) := deg F v % 2
      have d : Pack F (tally s) := by
        apply Pack.sparse hd
        · intro y x z hx _ ht _
          rw [← Multiset.count_eq_zero,count_tally] at ht
          exact (hs ⟨y,x,(mem_evenNbr x y).mpr ⟨hx,ht⟩⟩).elim
        · intro v
          simp [s,deg]
      refine ⟨_,d,?_⟩
      rw [card_tally]
      have le : ∀ v, s v ≤ 1 := fun v => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
      simpa using (Finset.sum_le_sum (s := Finset.univ) (fun v _ => le v))

/-- Star elimination. We keep the relation `R` fixed and track the actual
edges only on the remaining set of even-degree vertices. -/
theorem Peelable.pack {R : V → V → Prop} [DecidableRel R] {U : Finset V}
    (p : Peelable R U) (hd : Simple F) (hu : ∀ x, x ∈ U ↔ deg F x % 2 = 0)
    (ha : ∀ a ∈ U, ∀ b ∈ U, R a b ↔ s(a,b) ∈ F) :
    ∃ t, Pack F t ∧ t.card ≤ Fintype.card V := by
  induction p generalizing F with
  | free h =>
    apply Pack.independent hd
    intro x z hx hz hxz
    exact h _ ((hu _).mpr hx) _ ((hu _).mpr hz)
      ((ha _ ((hu _).mpr hx) _ ((hu _).mpr hz)).mpr hxz)
  | @peel U y hy ho hl _ ih =>
    have he (v : V) (hv : v ∈ U) : U.filter (R v) = evenNbr F v := by
      ext x
      rw [Finset.mem_filter,mem_evenNbr]
      exact ⟨fun h => ⟨(ha v hv x h.1).mp h.2,(hu _).mp h.1⟩,
        fun h => ⟨(hu _).mpr h.2,(ha v hv x ((hu _).mpr h.2)).mpr h.1⟩⟩
    rw [he y hy] at ho hl ih
    obtain ⟨E,hf⟩ := hd.takeStar y
    have hd' := hd
    conv at hd' => rw [hf]
    have hoy : deg E y % 2 = 1 := by
      have := (hu _).mp hy
      rw [hf,deg_star,if_pos rfl] at this
      omega
    have hu' (x : V) : x ∈ U \ insert y (evenNbr F y) ↔ deg E x % 2 = 0 := by
      constructor
      · intro h
        obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp h
        rw [Finset.mem_insert,not_or] at hx'
        have := (hu _).mp hx
        rw [hf,deg_star,if_neg hx'.1,if_neg hx'.2,add_zero] at this
        exact this
      · intro hx
        rcases new_even hd hf x hx with h|h
        · subst x; omega
        exact Finset.mem_sdiff.mpr ⟨(hu _).mpr h.1,fun hh => (Finset.mem_insert.mp hh).elim
          (fun heq => by subst x; omega) h.2⟩
    have ha' : ∀ a ∈ U \ insert y (evenNbr F y), ∀ b ∈ U \ insert y (evenNbr F y),
        R a b ↔ s(a,b) ∈ E := by
      intro a h1 b h2
      obtain ⟨ha1,ha2⟩ := Finset.mem_sdiff.mp h1
      obtain ⟨hb1,hb2⟩ := Finset.mem_sdiff.mp h2
      rw [ha _ ha1 _ hb1,hf,Multiset.mem_add]
      refine or_iff_right ?_
      intro hm
      rcases star_edge hm with h|h
      · exact ha2 (Finset.mem_insert.mpr (.inl h))
      · exact hb2 (Finset.mem_insert.mpr (.inl h))
    obtain ⟨t,d,ht⟩ := ih hd'.right hu' ha'
    have hpos : 1 ≤ t.count y := by rw [d.parity] at hoy; omega
    rcases hl with hone|hl
    · obtain ⟨r,d',hr⟩ := d.fill hd hf (Finset.Subset.refl _) (Fintype.card V)
        (fun _ _ => Finset.card_le_univ _) (.inr ⟨by omega,by intro i hi h; omega⟩)
      exact ⟨_,d',hr ▸ ht⟩
    · have hb (x : V) (hx : x ∈ evenNbr F y) : ((evenNbr F x).erase y).card ≤ 2 := by
        obtain ⟨had,hx'⟩ := (mem_evenNbr x y).mp hx
        have hy' : y ∈ evenNbr F x := (mem_evenNbr _ _).mpr
          ⟨Sym2.eq_swap ▸ had,(hu _).mp hy⟩
        have := hl x hx
        rw [he x ((hu _).mpr hx')] at this
        have := Finset.card_erase_add_one hy'
        omega
      obtain ⟨r,d',hr⟩ := d.fill hd hf (Finset.Subset.refl _) 2 hb
        (.inr ⟨by omega,by intro i hi h; omega⟩)
      exact ⟨_,d',hr ▸ ht⟩

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Gallai's bound for graphs with a peelable even-degree subgraph. -/
theorem gallai_of_peelable
    (p : Peelable G.Adj (Finset.univ.filter (fun x => G.degree x % 2 = 0))) :
    ∃ D : Finset G.Subgraph,
      (∀ H ∈ D, ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ H = p.toSubgraph) ∧
      IsDecomposition G D ∧ D.card ≤ ⌈(Fintype.card V : ℚ) / 2⌉₊ := by
  obtain ⟨t,d,h⟩ := p.pack (simple_edges G)
    (fun x => by simp [deg,countP_edges]) (fun _ _ _ _ => by simp)
  exact d.solution G (by omega)

/- The usual leaf criterion for a forest implies peelability. -/
omit [Fintype V] in
theorem Peelable.of_leaves {R : V → V → Prop} [DecidableRel R] {U : Finset V}
    (h : ∀ T ⊆ U, (∃ x ∈ T, ∃ z ∈ T, R x z) → ∃ y ∈ T, (T.filter (R y)).card = 1) :
    Peelable R U := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    by_cases he : ∃ x ∈ U, ∃ z ∈ U, R x z
    · obtain ⟨y,hy,hone⟩ := h U (Finset.Subset.refl _) he
      apply Peelable.peel y hy (by rw [hone]) (.inl hone)
      have hs : U \ insert y (U.filter (R y)) ⊆ U := Finset.sdiff_subset
      apply ih _ ⟨hs,?_⟩ (fun T hT => h T (hT.trans hs))
      exact fun le => (Finset.mem_sdiff.mp (le hy)).2 (Finset.mem_insert_self _ _)
    · exact .free fun x hx z hz hxz => he ⟨x,hx,z,hz,hxz⟩

end Erdos583
