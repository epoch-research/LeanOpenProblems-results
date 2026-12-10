import FormalConjecturesUtil

/-! # Counting host orders and flags

A flag consists of a full ordering of the vertices and a marked neighbor of its
head. Relabeling by a transposition identifies the fibers of the head map.
Consequently the average number of flags over an order is the average degree.
-/

namespace Erdos548.Count

universe u
variable {V : Type u}

/-- A list containing every vertex exactly once. -/
def Order (V : Type u) := {l : List V // l.Nodup ∧ ∀ v, v ∈ l}

namespace Order

@[ext] theorem ext {p q : Order V} (h : p.val = q.val) : p = q := Subtype.ext h

theorem nodup (p : Order V) : p.val.Nodup := p.property.1

theorem mem (p : Order V) (v : V) : v ∈ p.val := p.property.2 v

/-- Turn a permuted output list back into an order. -/
def ofPerm (p : Order V) {l : List V} (h : l.Perm p.val) : Order V :=
  ⟨l, h.nodup_iff.mpr p.nodup, fun v => h.mem_iff.mpr (p.mem v)⟩

theorem ne_nil [Nonempty V] (p : Order V) : p.val ≠ [] := by
  obtain ⟨v⟩ := ‹Nonempty V›
  intro h
  simpa [h] using p.mem v

/-- The root vertex of an order on a nonempty host. -/
def head [Nonempty V] (p : Order V) : V := p.val.head p.ne_nil

theorem cons_head_tail [Nonempty V] (p : Order V) : p.head :: p.val.tail = p.val :=
  List.cons_head_tail p.ne_nil

private noncomputable def listings (V : Type u) [Fintype V] : Finset (List V) := by
  classical
  exact (Finset.univ : Finset V).toList.permutations.toFinset

private theorem mem_listings [Fintype V] (l : List V) :
    l ∈ listings V ↔ l.Nodup ∧ ∀ v, v ∈ l := by
  classical
  simp only [listings, List.mem_toFinset, List.mem_permutations]
  constructor
  · intro h
    exact ⟨h.nodup_iff.mpr (Finset.nodup_toList _), fun v => h.mem_iff.mpr (by simp)⟩
  · rintro ⟨hd, hm⟩
    exact (List.perm_ext_iff_of_nodup hd (Finset.nodup_toList _)).mpr fun v =>
      iff_of_true (hm v) (by simp)

noncomputable instance [Fintype V] : Fintype (Order V) :=
  Fintype.subtype (listings V) mem_listings

instance [Fintype V] : Nonempty (Order V) :=
  ⟨⟨Finset.univ.toList, Finset.nodup_toList _, fun _ => by simp⟩⟩

theorem card_eq_factorial [Fintype V] : Fintype.card (Order V) = (Fintype.card V).factorial := by
  classical
  calc
    _ = (listings V).card := Fintype.subtype_card _ mem_listings
    _ = _ := by
      rw [listings, List.toFinset_card_of_nodup (List.nodup_permutations _ (Finset.nodup_toList _)),
        List.length_permutations, Finset.length_toList, Finset.card_univ]

/-- Relabel every entry by the same permutation of vertices. -/
def relabel (e : Equiv.Perm V) (p : Order V) : Order V :=
  ⟨p.val.map e, p.nodup.map e.injective,
    fun v => List.mem_map.mpr ⟨e.symm v, p.mem _, e.apply_symm_apply _⟩⟩

@[simp] theorem head_relabel [Nonempty V] (e : Equiv.Perm V) (p : Order V) :
    (p.relabel e).head = e p.head := List.head_map _

/-- Swapping `v` and `w` identifies the orders with those respective heads. -/
def headEquiv [Nonempty V] [DecidableEq V] (v w : V) :
    {p : Order V // p.head = v} ≃ {p : Order V // p.head = w} where
  toFun p := ⟨p.val.relabel (Equiv.swap v w), by simp [p.property]⟩
  invFun p := ⟨p.val.relabel (Equiv.swap v w), by simp [p.property]⟩
  left_inv p := Subtype.ext <| Order.ext <| by simp [relabel, List.map_map, Function.comp_def]
  right_inv p := Subtype.ext <| Order.ext <| by simp [relabel, List.map_map, Function.comp_def]

/-- A sum of head-dependent weights over all orders is a constant multiple of
its sum over vertices. The constant is independent of the reference head `v`. -/
theorem sum_head [Fintype V] [Nonempty V] [DecidableEq V] (v : V) (f : V → ℕ) :
    ∑ p : Order V, f p.head = (∑ x, f x) * Fintype.card {p : Order V // p.head = v} := by
  rw [← Fintype.sum_fiberwise' Order.head f, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  simp [Fintype.card_congr (headEquiv x v), Nat.mul_comm]

end Order

/-- An order with a marked neighbor of the first vertex. The neighbor itself
identifies its position because the order is nodup and contains all vertices. -/
abbrev Flag [Nonempty V] (G : SimpleGraph V) := (p : Order V) × G.neighborSet p.head

/-- Exact count, with denominators cleared: the average number of outgoing flags
is the degree sum divided by the number of vertices. -/
theorem card_flag_mul_card [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (Flag G) * Fintype.card V =
      (2 * G.edgeSet.ncard) * Fintype.card (Order V) := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have ho : Fintype.card (Order V) = Fintype.card V * Fintype.card {p : Order V // p.head = v} := by
    simpa using Order.sum_head v (fun _ => 1)
  have hf : Fintype.card (Flag G) =
      (2 * G.edgeSet.ncard) * Fintype.card {p : Order V // p.head = v} := by
    calc
      _ = ∑ p : Order V, G.degree p.head := by
        rw [Fintype.card_sigma]
        exact Finset.sum_congr rfl fun p _ => G.card_neighborSet_eq_degree p.head
      _ = _ := by
        simpa only [G.sum_degrees_eq_twice_card_edges, SimpleGraph.edgeFinset,
          Set.ncard_eq_toFinset_card'] using Order.sum_head v (fun x => G.degree x)
  rw [hf, ho]
  ac_rfl

/-- The sole interface needed from the scan is its injection. -/
theorem edge_bound_of_injective [Fintype V] [Nonempty V] (G : SimpleGraph V) {m : ℕ}
    (F : Flag G → Fin m × Order V) (hF : Function.Injective F) :
    2 * G.edgeSet.ncard ≤ m * Fintype.card V := by
  classical
  have h : Fintype.card (Flag G) ≤ m * Fintype.card (Order V) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective F hF
  apply Nat.le_of_mul_le_mul_right (c := Fintype.card (Order V)) _ Fintype.card_pos
  calc
    _ = Fintype.card (Flag G) * Fintype.card V := (card_flag_mul_card G).symm
    _ ≤ (m * Fintype.card (Order V)) * Fintype.card V := Nat.mul_le_mul_right _ h
    _ = _ := Nat.mul_right_comm ..

end Erdos548.Count
