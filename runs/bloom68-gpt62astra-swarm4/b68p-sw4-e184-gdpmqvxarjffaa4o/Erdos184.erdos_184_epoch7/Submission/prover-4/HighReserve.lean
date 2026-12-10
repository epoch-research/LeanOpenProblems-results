import Submission.HighPorts

/-! # Reserving fresh same-label ports

After the star stage, discard protected edges before calling the bounded-load selector.
Only the number of protected neighbors at each source matters; the protected family
need not itself have any particular shape or even consist of graph edges.
-/

namespace EG.High

open Finset SimpleGraph

universe u v
variable {V : Type u} {κ : Type v}

open scoped Classical in
/-- Available contacts, defined at *every* vertex, not just the sources. -/
noncomputable def availablePorts (G : SimpleGraph V) (lab : V → κ) (R : Finset V)
    (U : Finset (Sym2 V)) (x : V) : Finset V :=
  R.filter fun y => G.Adj x y ∧ lab x = lab y ∧ s(x,y) ∉ U

variable {G : SimpleGraph V} {lab : V → κ} {S R : Finset V} {U : Finset (Sym2 V)}
  {N : V → Finset V} {B r : ℕ}

@[simp] theorem mem_availablePorts {x y : V} :
    y ∈ availablePorts G lab R U x ↔ y ∈ R ∧ G.Adj x y ∧ lab x = lab y ∧ s(x,y) ∉ U := by
  classical exact mem_filter

theorem availablePorts_subset (G : SimpleGraph V) (lab : V → κ) (R : Finset V)
    (U : Finset (Sym2 V)) (x : V) : availablePorts G lab R U x ⊆ R :=
  fun _ hy => (mem_availablePorts.mp hy).1

private theorem mul_pow_step {a : ℕ} (ha : a ≤ r) (k : ℕ) : a * r^k ≤ r^(k+1) := by
  rw [pow_succ']; exact Nat.mul_le_mul_right _ ha

set_option exponentiation.threshold 978 in
/-- Even after paying for all protected neighbors, a full `r^977` contacts remain.
The two input filters may use arbitrary decision procedures. -/
theorem card_availablePorts_ge [Fintype V] {x : V} (hr : 64 ≤ r)
    {dc : DecidablePred fun y => G.Adj x y ∧ lab x = lab y}
    {du : DecidablePred fun y => s(x,y) ∈ U}
    (hown : r^978 ≤ (@filter V _ dc R).card) (hU : (@filter V _ du univ).card ≤ r^710) :
    r^977 ≤ (availablePorts G lab R U x).card := by
  classical
  let C := @filter V _ dc R
  let D := @filter V _ du univ
  have cover : C ⊆ availablePorts G lab R U x ∪ D := by
    intro y hy
    obtain ⟨hyR, hxy, hl⟩ := mem_filter.mp hy
    by_cases hu : s(x,y) ∈ U
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ y, hu⟩)
    · exact mem_union_left _ (mem_availablePorts.mpr ⟨hyR, hxy, hl, hu⟩)
  have hpos : 0 < r := by omega
  apply Nat.le_of_add_le_add_right (b := D.card)
  calc
    r^977 + D.card ≤ r^977 + r^710 := Nat.add_le_add_left hU _
    _ ≤ r^977 + r^977 := Nat.add_le_add_left (Nat.pow_le_pow_right hpos (by decide)) _
    _ = 2 * r^977 := (two_mul _).symm
    _ ≤ r^978 := mul_pow_step (by omega) 977
    _ ≤ C.card := hown
    _ ≤ _ := (card_le_card cover).trans (card_union_le ..)

set_option exponentiation.threshold 1077 in
private theorem selector_room {m : ℕ} (hr : 64 ≤ r) (hm : m ≤ r^1001) :
    3 * m + 3 * r^100 ≤ r^977 * r^100 := by
  have hpos : 0 < r := by omega
  calc
    3 * m + 3 * r^100 ≤ 3 * r^1001 + 3 * r^1001 := Nat.add_le_add (Nat.mul_le_mul_left _ hm)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hpos (by decide)))
    _ = 6 * r^1001 := (Nat.add_mul 3 3 _).symm
    _ ≤ r^1002 := mul_pow_step (by omega) 1001
    _ ≤ r^(977+100) := Nat.pow_le_pow_right hpos (by decide)
    _ = _ := Nat.pow_add ..

/-- Every reserved edge is real, fresh, and monochromatic, with a source-to-reservoir
orientation. This applies to the entire reservation, even to slots never assigned. -/
theorem PortSystem.reserved_spec (P : PortSystem S R (availablePorts G lab R U) B)
    {e : Sym2 V} (he : e ∈ P.reserved) :
    e ∈ G.edgeSet ∧ e ∉ U ∧ (Sym2.map lab e).IsDiag ∧ ∃ x ∈ S, ∃ y ∈ R, e = s(x,y) := by
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_reserved.mp he
  obtain ⟨hyR, hxy, hl, hf⟩ := mem_availablePorts.mp (P.subset_N x hy)
  exact ⟨G.mem_edgeSet.mpr hxy, hf, Sym2.mk_isDiag_iff.mpr hl, x, hx, y, hyR, rfl⟩

theorem PortSystem.card_reserved_le_ambient [Fintype V] (P : PortSystem S R N B) :
    P.reserved.card ≤ 3 * Fintype.card V :=
  P.card_reserved_le.trans (Nat.mul_le_mul_left 3 S.card_le_univ)

theorem PortSystem.card_reserved_neighbors_le_pow (P : PortSystem S R N (r^100)) (hr : 64 ≤ r)
    (T : Finset V) (x : V) [DecidablePred fun y => s(x,y) ∈ P.reserved] :
    (T.filter fun y => s(x,y) ∈ P.reserved).card ≤ r^100 := by
  have hb : 3 ≤ r^100 := (show 3 ≤ r by omega).trans (Nat.le_pow (by decide))
  exact (P.card_reserved_neighbors_le T x).trans (max_le hb le_rfl)

/-- Booking all ports against any previous edge family costs at most `r^100` additional
neighbors, even when the router only tracks neighbors in a smaller pool `T`. -/
theorem PortSystem.card_union_reserved_neighbors_le [DecidableEq (Sym2 V)]
    (P : PortSystem S R N (r^100)) (hr : 64 ≤ r) (U : Finset (Sym2 V)) (T : Finset V) (x : V)
    [du : DecidablePred fun y => s(x,y) ∈ U] [DecidablePred fun y => s(x,y) ∈ U ∪ P.reserved] :
    (T.filter fun y => s(x,y) ∈ U ∪ P.reserved).card ≤ (T.filter fun y => s(x,y) ∈ U).card + r^100 := by
  classical
  let old := @filter V _ du T
  let new := T.filter fun y => s(x,y) ∈ P.reserved
  calc
    _ = (old ∪ new).card := by
      congr 1; ext y
      simp only [old, new, mem_filter, mem_union, and_or_left]
    _ ≤ old.card + new.card := card_union_le ..
    _ ≤ _ := Nat.add_le_add_left (P.card_reserved_neighbors_le_pow hr T x) _

section Construction

variable [Fintype V] (G : SimpleGraph V) (lab : V → κ) (S R : Finset V) (U : Finset (Sym2 V))
  (r : ℕ) (hr : 64 ≤ r) (hm : Fintype.card V ≤ r^1001) (hSR : Disjoint S R)
  {dc : (x : V) → DecidablePred fun y => G.Adj x y ∧ lab x = lab y}
  {du : (x : V) → DecidablePred fun y => s(x,y) ∈ U}
  (hown : ∀ x ∈ S, r^978 ≤ (@filter V _ (dc x) R).card)
  (hU : ∀ x, (@filter V _ (du x) univ).card ≤ r^710)

include hr hm hSR hown hU

/-- Reserve three fresh contacts per source, with incoming load at most `r^100`.
No decidability of labels or adjacency is required beyond the supplied counts. -/
noncomputable def makePorts : PortSystem S R (availablePorts G lab R U) (r^100) :=
  portSystem S R _ hSR (fun x _ => availablePorts_subset G lab R U x)
    (fun x hx => card_availablePorts_ge hr (hown x hx) (hU x)) (Nat.pow_pos (by omega))
    (selector_room hr (S.card_le_univ.trans hm))

/-- Existential form collecting the edge, size and pointwise degree guarantees. -/
theorem exists_reservedPorts : ∃ P : PortSystem S R (availablePorts G lab R U) (r^100),
    (∀ e ∈ P.reserved, e ∈ G.edgeSet ∧ e ∉ U ∧ (Sym2.map lab e).IsDiag ∧
      ∃ x ∈ S, ∃ y ∈ R, e = s(x,y)) ∧ P.reserved.card ≤ 3 * Fintype.card V ∧
    ∀ (T : Finset V) (x : V) [DecidablePred fun y => s(x,y) ∈ P.reserved],
      (T.filter fun y => s(x,y) ∈ P.reserved).card ≤ r^100 := by
  let P := makePorts G lab S R U r hr hm hSR hown hU
  exact ⟨P, fun _ he => P.reserved_spec he, P.card_reserved_le_ambient,
    fun T x _ => P.card_reserved_neighbors_le_pow hr T x⟩

end Construction
end EG.High

/-- info: 'EG.High.makePorts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms EG.High.makePorts
