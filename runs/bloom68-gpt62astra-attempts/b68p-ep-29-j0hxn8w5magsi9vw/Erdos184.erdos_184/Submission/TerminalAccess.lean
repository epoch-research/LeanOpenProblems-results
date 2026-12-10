import Submission.Pools

/-! # Four reserved accesses per outside vertex and pool

The greedy ledger is shared by the two pools. In particular the injection below
is on `Sym2` edges, not directed pairs. -/

namespace EG184.Terminal
open Finset SimpleGraph

variable {V : Type*} [Fintype V]

/-- Source, pool, tip/base role, copy within that role. -/
abbrev Slot (V : Type*) := V × Bool × Bool × Fin 2

open scoped Classical in
noncomputable def eligible (U : Bool → Finset V) : Finset (Slot V) :=
  univ.filter fun t => t.1 ∉ U t.2.1

/-- A partial reservation, or a full one when `s = eligible U`. -/
structure Reserved (G : SimpleGraph V) (U : Bool → Finset V) (l : ℕ)
    (s : Finset (Slot V)) (a : Slot V → V) : Prop where
  valid : ∀ t ∈ s, a t ∈ Pools.nbr G (U t.2.1) t.1
  unique : (s : Set (Slot V)).InjOn (fun t => s(t.1, a t))
  load : open scoped Classical in ∀ v, (s.filter fun t => a t = v).card ≤ l

omit [Fintype V] in
private theorem source_card (s : Finset (Slot V)) (v : V) :
    open scoped Classical in (s.filter fun t => t.1 = v).card ≤ 8 := by
  classical
  have h : (s.filter fun t => t.1 = v) ⊆ {v} ×ˢ (univ : Finset (Bool × Bool × Fin 2)) := by
    intro t ht
    exact mem_product.mpr ⟨mem_singleton.mpr (mem_filter.mp ht).2, mem_univ _⟩
  simpa using card_le_card h

private theorem slot_card (s : Finset (Slot V)) : s.card ≤ 8 * Fintype.card V := by
  simpa [Slot, Nat.mul_comm, Nat.mul_assoc] using card_le_univ s

/-- Exclude both orientations of old incident edges. At most eight old slots
start here, and at most `l` end here. Among remaining neighbors choose an
anchor with fewer than `l` old uses by finite pigeonhole. -/
theorem exists_reservation {G : SimpleGraph V} {U : Bool → Finset V} {q l : ℕ}
    (neighbors : ∀ j v, q ≤ (Pools.nbr G (U j) v).card)
    (room : 8 * Fintype.card V < (q - (8+l))*l) :
    ∃ a, Reserved G U l (eligible U) a := by
  classical
  suffices build : ∀ s : Finset (Slot V), ∃ a, Reserved G U l s a from build _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨Prod.fst, by constructor <;> simp⟩
  | insert k s hk ih =>
    obtain ⟨a, old⟩ := ih
    let x := k.1
    let out := (s.filter fun t => t.1 = x).image a
    let inc := (s.filter fun t => a t = x).image Prod.fst
    let N := Pools.nbr G (U k.2.1) x
    have ho : out.card ≤ 8 := card_image_le.trans (source_card s x)
    have hi : inc.card ≤ l := card_image_le.trans (old.load x)
    have hN := neighbors k.2.1 x
    have hbad : (out ∪ inc).card ≤ 8+l := (card_union_le ..).trans (Nat.add_le_add ho hi)
    have hsize : q - (8+l) ≤ (N \ (out ∪ inc)).card :=
      (show q - (8+l) ≤ N.card - (out ∪ inc).card by dsimp [N]; omega).trans (le_card_sdiff ..)
    obtain ⟨y, hy, hload⟩ := exists_card_fiber_lt_of_card_lt_mul (f := a)
      ((slot_card s).trans_lt (room.trans_le (Nat.mul_le_mul_right l hsize)))
    obtain ⟨hyN, hfree⟩ := mem_sdiff.mp hy
    have fresh (t) (ht : t ∈ s) : s(t.1, a t) ≠ s(x,y) := by
      intro h
      rcases Sym2.eq_iff.mp h with ⟨hx, he⟩ | ⟨he, hx⟩
      · exact hfree (mem_union_left inc (mem_image.mpr ⟨t, mem_filter.mpr ⟨ht,hx⟩, he⟩))
      · exact hfree (mem_union_right out (mem_image.mpr ⟨t, mem_filter.mpr ⟨ht,hx⟩, he⟩))
    let a' := Function.update a k y
    have hold (t) (ht : t ∈ s) : a' t = a t :=
      Function.update_of_ne (ne_of_mem_of_not_mem ht hk) ..
    have hnew : a' k = y := Function.update_self ..
    refine ⟨a', ⟨?_, ?_, ?_⟩⟩
    · intro t ht
      rcases mem_insert.mp ht with rfl | ht
      · rwa [hnew]
      · rw [hold t ht]; exact old.valid t ht
    · rw [coe_insert, Set.injOn_insert hk]
      refine ⟨fun t ht u hu he => old.unique ht hu (by simpa only [hold t ht, hold u hu] using he), ?_⟩
      rintro ⟨t, ht, he⟩
      exact fresh t ht (by simpa only [hold t ht, hnew] using he)
    · intro v
      have eq := filter_congr (s := s) (p := fun t => a' t = v) (q := fun t => a t = v)
        fun t ht => by rw [hold t ht]
      rw [filter_insert, eq, hnew]
      split_ifs with h
      · subst v
        exact (card_insert_le ..).trans hload
      · exact old.load v

open scoped Classical in
/-- Active slots of just one pool. -/
noncomputable def ports (U : Bool → Finset V) (j : Bool) : Finset (Slot V) :=
  (eligible U).filter fun t => t.2.1 = j

@[simp] theorem mem_ports {U : Bool → Finset V} {j : Bool} {t : Slot V} :
    t ∈ ports U j ↔ t.1 ∉ U t.2.1 ∧ t.2.1 = j := by classical simp [ports, eligible]

open scoped Classical in
noncomputable def reservedEdges (U : Bool → Finset V) (a : Slot V → V) (j : Bool) :=
  (ports U j).image (fun t => s(t.1, a t))

variable {G : SimpleGraph V} {U : Bool → Finset V} {a : Slot V → V} {l : ℕ}

namespace Reserved
variable (A : Reserved G U l (eligible U) a)

include A in
theorem anchor {j : Bool} {t : Slot V} (ht : t ∈ ports U j) : a t ∈ U j ∧ G.Adj t.1 (a t) := by
  classical
  obtain ⟨he, rfl⟩ := mem_filter.mp ht
  exact (Pools.mem_nbr G).mp (A.valid t he)

include A in
open scoped Classical in
theorem real (j : Bool) : reservedEdges U a j ⊆ G.edgeFinset := by
  classical
  intro e he
  obtain ⟨t, ht, rfl⟩ := mem_image.mp he
  exact mem_edgeFinset.mpr (A.anchor ht).2

include A in
theorem disjoint : Disjoint (reservedEdges U a false) (reservedEdges U a true) := by
  classical
  apply Finset.disjoint_left.mpr
  rintro e h₀ h₁
  obtain ⟨t, ht, rfl⟩ := mem_image.mp h₀
  obtain ⟨w, hw, he⟩ := mem_image.mp h₁
  obtain rfl := A.unique (mem_filter.mp hw).1 (mem_filter.mp ht).1 he
  exact Bool.noConfusion ((mem_ports.mp hw).2.symm.trans (mem_ports.mp ht).2)

include A in
/-- No reservation is internal to *either* pool, including reservations
whose two ends both belong to the union. -/
theorem external (hd : Disjoint (U false) (U true)) (i j : Bool) :
    Disjoint (reservedEdges U a i) (U j).sym2 := by
  classical
  apply Finset.disjoint_left.mpr
  intro e he hin
  obtain ⟨t, ht, rfl⟩ := mem_image.mp he
  have hx : t.1 ∉ U i := (mem_ports.mp ht).2 ▸ (mem_ports.mp ht).1
  have hy := (A.anchor ht).1
  have hw := mem_sym2_iff.mp hin
  have hx' := hw t.1 (Sym2.mem_iff.mpr (Or.inl rfl))
  have hy' := hw (a t) (Sym2.mem_iff.mpr (Or.inr rfl))
  cases i <;> cases j <;> first | exact hx hx' | exact Finset.disjoint_left.mp hd hy hy' |
    exact Finset.disjoint_left.mp hd hy' hy

end Reserved

/-- Four slots (two roles times two copies) per outside source of one pool. -/
theorem card_reservedEdges (U : Bool → Finset V) (a : Slot V → V) (j : Bool) :
    (reservedEdges U a j).card ≤ 4 * Fintype.card V := by
  classical
  have sub : ports U j ⊆ (univ : Finset V) ×ˢ (({j} : Finset Bool) ×ˢ (univ : Finset (Bool × Fin 2))) := by
    intro t ht
    exact mem_product.mpr ⟨mem_univ _, mem_product.mpr ⟨mem_singleton.mpr (mem_ports.mp ht).2, mem_univ _⟩⟩
  exact card_image_le.trans ((card_le_card sub).trans (by simp [Nat.mul_comm]))

end EG184.Terminal
