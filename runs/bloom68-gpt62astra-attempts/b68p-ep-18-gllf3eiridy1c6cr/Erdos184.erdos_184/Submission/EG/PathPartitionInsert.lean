import Submission.EG.PathPartitionRotate

/-! Exact endpoint budgets. Replay a list of unused edges with a single missing
terminal. At each step the only possible vertex without a terminal is the
current pivot, not one of its neighbors. This lets us undo and replay a whole
old path when insertion would otherwise overload both new endpoints. -/

namespace EG.PathPacking

/-- Move a one-terminal deficit along a sequence of unused edges. -/
theorem replay {V : Vs} {E : Ed} (h : On V E) {T : Multiset ℕ}
    (hT : ∀ z ∈ V, z ∈ T) (a : ℕ) (b : List ℕ) (D : Bag) (hg : Valid V D)
    (he : edges D + links (a::b) = E.val) (ht : ends D + {a} = T) :
    ∃ D', Valid V D' ∧ edges D' = E.val ∧ ends D' + {b.getLastD a} = T := by
  induction b generalizing a D with
  | nil => exact ⟨D,hg,by simpa [links] using he,by simpa using ht⟩
  | cons x b ih =>
    rw [links, ← add_assoc] at he
    have hle : edges D + {s(a,x)} ≤ E.val := he ▸ Multiset.le_add_right ..
    have hn := Multiset.nodup_add.mp (Multiset.nodup_of_le hle E.nodup)
    have hax : s(a,x) ∈ E := Multiset.mem_of_le hle (by simp)
    have hsub : edges D ≤ E.val := (Multiset.le_add_right ..).trans hle
    obtain ⟨D',hg',he',ht'⟩ := transfer (h _ _ hax).1 hg hn.1
      (by simpa using hn.2.2) (v := x) (by
        intro z hz
        have haz : s(a,z) ∈ E := hz.elim (fun e => e ▸ hax) (Multiset.mem_of_le hsub)
        obtain ⟨-,hzV,haz'⟩ := h _ _ haz
        exact ⟨haz'.symm, by simpa [← ht, haz'.symm] using hT z hzV⟩)
    simpa only [List.getLastD_cons] using ih x D' hg' (by rw [he', add_comm {s(a,x)}]; exact he)
      (ht'.trans ht)

theorem replay_list {V : Vs} {E : Ed} (h : On V E) {T : Multiset ℕ}
    (hT : ∀ z ∈ V, z ∈ T) {p : List ℕ} (hp : p ≠ []) (D : Bag) (hg : Valid V D)
    (he : edges D + links p = E.val) (ht : ends D + {p.headD 0} = T) :
    ∃ D', Valid V D' ∧ edges D' = E.val ∧ ends D' + {p.getLastD 0} = T := by
  obtain ⟨a,b,rfl⟩ := List.exists_cons_of_ne_nil hp
  rw [List.getLastD_cons]
  exact replay h hT a b D hg he (by simpa using ht)

/-- Degree as the number of incident unordered edges. -/
def deg (E : Ed) (z : ℕ) := (E.filter (fun e => z ∈ e)).card

def budget (E : Ed) (z : ℕ) := 2 - deg E z % 2

theorem budget_bounds (E : Ed) (z : ℕ) : 1 ≤ budget E z ∧ budget E z ≤ 2 := by
  unfold budget; omega

theorem deg_insert {E : Ed} {u v : ℕ} (hm : s(u,v) ∉ E) (z : ℕ) :
    deg (insert s(u,v) E) z = if z = u ∨ z = v then deg E z + 1 else deg E z := by
  unfold deg
  rw [Finset.filter_insert]
  simp only [Sym2.mem_iff]
  split <;> simp_all

theorem budget_insert {E : Ed} {u v : ℕ} (hm : s(u,v) ∉ E) (z : ℕ) :
    budget (insert s(u,v) E) z = if z = u ∨ z = v then 3 - budget E z else budget E z := by
  unfold budget; rw [deg_insert hm]; split <;> omega

def Packed (V : Vs) (E : Ed) : Prop := ∃ D : Bag,
    Valid V D ∧ edges D = E.val ∧ ∀ z ∈ V, (ends D).count z = budget E z

theorem packed_empty (V : Vs) : Packed V ∅ := by
  induction V using Finset.induction_on with
  | empty => exact ⟨0,by simp [Valid],by simp [edges],by simp⟩
  | insert v V hv ih =>
    obtain ⟨D,hg,he,hb⟩ := ih
    have hz : v ∉ ends D := by
      intro h
      obtain ⟨p,hp,ht⟩ := Multiset.mem_bind.mp h
      obtain ⟨q, hpq, hq,-,-⟩ := orient ht
      have hgood := (hg _ hp).perm hpq
      obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil hgood.1
      exact hv (hq ▸ hgood.2.2 _ List.mem_cons_self)
    refine ⟨[v] ::ₘ D, ?_, by simpa [edges, links] using he, ?_⟩
    · intro l hl
      rcases Multiset.mem_cons.mp hl with rfl | hl
      · simp [Good]
      · exact ⟨(hg _ hl).1,(hg _ hl).2.1,fun z hz => Finset.mem_insert_of_mem ((hg _ hl).2.2 z hz)⟩
    · intro z hzV
      rcases Finset.mem_insert.mp hzV with rfl | hzV
      · simp [ends, tips, budget, deg, Multiset.count_eq_zero.mpr hz]
      · have hne : z ≠ v := fun e => hv (e ▸ hzV)
        simpa [ends, tips, Multiset.count_add, Multiset.count_singleton, hne] using hb z hzV

/-- The easy asymmetric insertion: move a terminal from a vertex with two to
one with a single terminal. -/
theorem insert_mixed {V : Vs} {E : Ed} {u v : ℕ} (hm : s(u,v) ∉ E)
    (h : On V (insert s(u,v) E)) {D : Bag} (hg : Valid V D) (he : edges D = E.val)
    (hb : ∀ z ∈ V, (ends D).count z = budget E z) (hu : budget E u = 1) (hv : budget E v = 2) :
    Packed V (insert s(u,v) E) := by
  obtain ⟨huV,hvV,huv⟩ := h u v (Finset.mem_insert_self ..)
  obtain ⟨D',hg',he',ht'⟩ := transfer huV hg (he ▸ E.nodup) (v := v) (by rwa [he]) (by
    intro z hz
    have hmem : s(u,z) ∈ insert s(u,v) E := hz.elim (fun e => e ▸ Finset.mem_insert_self ..)
      (fun hm' => Finset.mem_insert_of_mem (show s(u,z) ∈ E.val by rwa [← he]))
    obtain ⟨-,hzV,huz⟩ := h _ _ hmem
    exact ⟨huz.symm, Multiset.count_pos.mp ((hb z hzV) ▸ (budget_bounds E z).1)⟩)
  refine ⟨D',hg',by rw [he',he,Finset.insert_val_of_notMem hm,Multiset.singleton_add],?_⟩
  intro z hzV
  have eqn := congrArg (Multiset.count z) ht'
  simp only [Multiset.count_add,Multiset.count_singleton] at eqn
  rw [hb z hzV] at eqn
  rw [budget_insert hm]
  by_cases hzu : z = u <;> by_cases hzv : z = v <;> simp_all

/-- Detach an entire path at `u` and replay it, followed by the new edge.
This consumes one end at each of `u` and `v`, rather than introducing a path. -/
theorem insert_double {V : Vs} {E : Ed} {u v : ℕ} (hm : s(u,v) ∉ E)
    (h : On V (insert s(u,v) E)) {D : Bag} (hg : Valid V D) (he : edges D = E.val)
    (hb : ∀ z ∈ V, (ends D).count z = budget E z) (hu : budget E u = 2) (hv : budget E v = 2) :
    Packed V (insert s(u,v) E) := by
  obtain ⟨huV,hvV,huv⟩ := h u v (Finset.mem_insert_self ..)
  have hpos (z) (hz : z ∈ V) : z ∈ ends D :=
    Multiset.count_pos.mp ((hb z hz) ▸ (budget_bounds E z).1)
  obtain ⟨p,hp,huend⟩ := Multiset.mem_bind.mp (hpos u huV)
  obtain ⟨q,hpq,hqu,hqe,hqt⟩ := orient huend
  have hq := (hg p hp).perm hpq
  obtain ⟨R,rfl⟩ := Multiset.exists_cons_of_mem hp
  let T := ends R + {q.getLastD 0}
  have htotal : ends (p ::ₘ R) = T + {u} := by
    rw [ends, Multiset.cons_bind, ← hqt, tips, hqu]; change ({u} + {q.getLastD 0}) + R.bind tips = (R.bind tips + {q.getLastD 0}) + {u}
    ac_rfl
  have hT : ∀ z ∈ V, z ∈ T := by
    intro z hz
    by_cases hzu : z = u
    · subst z
      have eqn := hb u huV
      rw [hu, htotal, Multiset.count_add, Multiset.count_singleton_self] at eqn
      apply Multiset.count_pos.mp; omega
    · simpa [htotal, hzu] using hpos z hz
  let walk := (v::q).reverse
  have wh : walk.headD 0 = q.getLastD 0 := by
    simp only [walk, List.headD_eq_head?_getD, List.head?_reverse, List.getLast?_cons_of_ne_nil hq.1,
      List.getLastD_eq_getLast?]
  have wl : walk.getLastD 0 = v := by simp [walk]
  have we : links walk = {s(u,v)} + links p := by
    change links (v::q).reverse = _
    rw [links_reverse,links_prepend v hq.1,hqe,hqu,Sym2.eq_swap]
  have re : edges R + links walk = (insert s(u,v) E).val := by
    rw [we, Finset.insert_val_of_notMem hm, ← Multiset.singleton_add, ← he]
    simp only [edges, Multiset.cons_bind]
    ac_rfl
  obtain ⟨D',hg',he',ht'⟩ := replay_list h hT (p := walk) (by simp [walk]) R
    (fun l hl => hg _ (Multiset.mem_cons_of_mem hl)) re (by rw [wh])
  rw [wl] at ht'
  refine ⟨D',hg',he',?_⟩
  intro z hzV
  have eqn := congrArg (Multiset.count z) (htotal.trans (congrArg (· + {u}) ht'.symm))
  simp only [Multiset.count_add,Multiset.count_singleton] at eqn
  rw [hb z hzV] at eqn
  rw [budget_insert hm]
  by_cases hzu : z = u <;> by_cases hzv : z = v <;> simp_all

/-- Inserting an edge toggles each of its two budgets between one and two.
If both increase, add a single edge-path; if only one increases, transfer a
terminal to it. If both decrease, use `insert_double`. -/
theorem packed_of_on {V : Vs} {E : Ed} (h : On V E) : Packed V E := by
  induction E using Finset.induction_on with
  | empty => exact packed_empty V
  | insert e E hm ih =>
    induction e using Sym2.inductionOn with | _ u v =>
    obtain ⟨D,hg,he,hb⟩ := ih (fun x y hxy => h x y (Finset.mem_insert_of_mem hxy))
    have hbu := budget_bounds E u
    have hbv := budget_bounds E v
    by_cases hu : budget E u = 2
    · by_cases hv : budget E v = 2
      · exact insert_double hm h hg he hb hu hv
      · rw [Sym2.eq_swap (a := u) (b := v)] at hm h ⊢
        exact insert_mixed hm h hg he hb (by omega) hu
    · by_cases hv : budget E v = 2
      · exact insert_mixed hm h hg he hb (by omega) hv
      · have hu' : budget E u = 1 := by omega
        have hv' : budget E v = 1 := by omega
        obtain ⟨huV,hvV,huv⟩ := h u v (Finset.mem_insert_self ..)
        refine ⟨[u,v] ::ₘ D, ?_, ?_, ?_⟩
        · intro l hl
          rcases Multiset.mem_cons.mp hl with rfl | hl
          · simp [Good, huv, huV, hvV]
          · exact hg _ hl
        · simp only [edges, Multiset.cons_bind, links, add_zero, Finset.insert_val_of_notMem hm,
            Multiset.singleton_add]; rw [← he]
        · intro z hzV
          rw [budget_insert hm]
          simp only [ends, Multiset.cons_bind, tips, Multiset.count_add, Multiset.count_singleton,
            List.headD_cons, List.getLastD_cons, List.getLastD_nil]
          by_cases hzu : z = u <;> by_cases hzv : z = v <;> simp_all [ends]

end EG.PathPacking
