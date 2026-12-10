import FormalConjecturesUtil

/-! A binary potential for a balanced signed graph. -/

open SimpleGraph

namespace Erdos74

/-- The sum of an unoriented `ZMod 2` edge signature along a walk. -/
def signedWalkSum {V : Type*} {G : SimpleGraph V}
    (w : Sym2 V → ZMod 2) {u v : V} (p : G.Walk u v) : ZMod 2 :=
  (p.edges.map w).sum

@[simp] lemma signedWalkSum_nil {V : Type*} {G : SimpleGraph V}
    (w : Sym2 V → ZMod 2) (u : V) :
    signedWalkSum w (Walk.nil : G.Walk u u) = 0 := rfl

@[simp] lemma signedWalkSum_cons {V : Type*} {G : SimpleGraph V}
    (w : Sym2 V → ZMod 2) {u v x : V} (h : G.Adj u v) (p : G.Walk v x) :
    signedWalkSum w (Walk.cons h p) = w s(u, v) + signedWalkSum w p := rfl

@[simp] lemma signedWalkSum_append {V : Type*} {G : SimpleGraph V}
    (w : Sym2 V → ZMod 2) {u v x : V} (p : G.Walk u v) (q : G.Walk v x) :
    signedWalkSum w (p.append q) = signedWalkSum w p + signedWalkSum w q := by
  simp [signedWalkSum, Walk.edges_append, List.map_append, List.sum_append]

@[simp] lemma signedWalkSum_reverse {V : Type*} {G : SimpleGraph V}
    (w : Sym2 V → ZMod 2) {u v : V} (p : G.Walk u v) :
    signedWalkSum w p.reverse = signedWalkSum w p := by
  simp [signedWalkSum, Walk.edges_reverse, List.map_reverse]

@[simp] lemma signedWalkSum_copy {V : Type*} {G : SimpleGraph V}
    (w : Sym2 V → ZMod 2) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') :
    signedWalkSum w (p.copy hu hv) = signedWalkSum w p := by
  simp [signedWalkSum]

@[simp] lemma signedWalkSum_toWalk {V : Type*} {G : SimpleGraph V}
    (w : Sym2 V → ZMod 2) {u v : V} (h : G.Adj u v) :
    signedWalkSum w h.toWalk = w s(u, v) := by
  simp [signedWalkSum, h.edges_toWalk]

/-- Balanced signatures admit a potential, component by component. -/
theorem exists_binary_potential_of_closed_walks {V : Type*} (G : SimpleGraph V)
    (w : Sym2 V → ZMod 2)
    (hbalanced : ∀ (u : V) (p : G.Walk u u), signedWalkSum w p = 0) :
    ∃ b : V → ZMod 2, ∀ ⦃u v : V⦄, G.Adj u v → w s(u, v) = b u + b v := by
  classical
  let r : G.ConnectedComponent → V := fun C ↦ (Quot.exists_rep C).choose
  have hr (C : G.ConnectedComponent) : G.connectedComponentMk (r C) = C :=
    (Quot.exists_rep C).choose_spec
  let p (v : V) : G.Walk (r (G.connectedComponentMk v)) v :=
    Classical.choice (ConnectedComponent.exact (hr (G.connectedComponentMk v)))
  let b (v : V) : ZMod 2 := signedWalkSum w (p v)
  refine ⟨b, ?_⟩
  intro u v huv
  have hroot : r (G.connectedComponentMk v) = r (G.connectedComponentMk u) :=
    congrArg r (ConnectedComponent.connectedComponentMk_eq_of_adj huv).symm
  let q : G.Walk (r (G.connectedComponentMk u)) v := (p v).copy hroot rfl
  have hzero := hbalanced _ (((p u).append huv.toWalk).append q.reverse)
  have hz : b u + w s(u, v) + b v = 0 := by
    simpa [q, b] using hzero
  have hbu : b u + b u = 0 := CharTwo.add_self_eq_zero _
  have hbv : b v + b v = 0 := CharTwo.add_self_eq_zero _
  calc
    w s(u, v) = (b u + w s(u, v) + b v) + (b u + b v) := by
      calc
        _ = w s(u, v) + (b u + b u) + (b v + b v) := by rw [hbu, hbv]; simp
        _ = _ := by ring
    _ = b u + b v := by rw [hz]; simp

lemma signedWalkSum_add_one {V : Type*} {G : SimpleGraph V}
    (w : Sym2 V → ZMod 2) {u v : V} (p : G.Walk u v) :
    signedWalkSum (fun e ↦ w e + 1) p = signedWalkSum w p + (p.length : ZMod 2) := by
  induction p with
  | nil => simp
  | cons h p ih =>
      simp only [signedWalkSum_cons, Walk.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring

/-- A signature whose closed-walk parity is the walk-length parity is a cut's bad-edge signature. -/
theorem exists_binary_cut_of_full_parity_signature {V : Type*} (G : SimpleGraph V)
    (D : Sym2 V → ZMod 2)
    (hD : ∀ (u : V) (p : G.Walk u u), signedWalkSum D p = (p.length : ZMod 2)) :
    ∃ b : V → ZMod 2, ∀ ⦃u v : V⦄, G.Adj u v → D s(u, v) = 1 + (b u - b v) := by
  obtain ⟨b, hb⟩ := exists_binary_potential_of_closed_walks G (fun e ↦ D e + 1) (by
    intro u p
    rw [signedWalkSum_add_one, hD]
    exact CharTwo.add_self_eq_zero _)
  refine ⟨b, ?_⟩
  intro u v huv
  have h := hb huv
  have hbv : b v + b v = 0 := CharTwo.add_self_eq_zero _
  have htwo : (1 : ZMod 2) + 1 = 0 := by decide
  linear_combination h + hbv - htwo

/-- Integer-valued version, directly matching the approximate-potential assembler. -/
theorem exists_integer_cut_of_full_parity_signature {V : Type*} (G : SimpleGraph V)
    (D : Sym2 V → ZMod 2)
    (hD : ∀ (u : V) (p : G.Walk u u), signedWalkSum D p = (p.length : ZMod 2)) :
    ∃ b : V → ℤ, (∀ v, b v = 0 ∨ b v = 1) ∧
      ∀ ⦃u v : V⦄, G.Adj u v → D s(u, v) = 1 + ((b u - b v : ℤ) : ZMod 2) := by
  obtain ⟨b, hb⟩ := exists_binary_cut_of_full_parity_signature G D hD
  refine ⟨fun v ↦ (b v).val, ?_, ?_⟩
  · intro v
    change ((b v).val : ℤ) = 0 ∨ ((b v).val : ℤ) = 1
    have hv := (b v).val_lt
    omega
  · intro u v huv
    simpa using hb huv

/-- The bad-edge signature of an arbitrary binary vertex assignment. -/
def binaryCutSignature {V : Type*} (b : V → ZMod 2) : Sym2 V → ZMod 2 :=
  Sym2.lift ⟨fun u v ↦ 1 + (b u + b v), by intros; ring⟩

@[simp] lemma binaryCutSignature_mk {V : Type*} (b : V → ZMod 2) (u v : V) :
    binaryCutSignature b s(u, v) = 1 + (b u + b v) := rfl

lemma signedWalkSum_binaryCutSignature {V : Type*} {G : SimpleGraph V}
    (b : V → ZMod 2) {u v : V} (p : G.Walk u v) :
    signedWalkSum (binaryCutSignature b) p = (p.length : ZMod 2) + (b u + b v) := by
  induction p with
  | nil => simp [CharTwo.add_self_eq_zero]
  | @cons u v x huv p ih =>
      simp only [signedWalkSum_cons, binaryCutSignature_mk, Walk.length_cons,
        Nat.cast_add, Nat.cast_one, ih]
      have hv : b v + b v = 0 := CharTwo.add_self_eq_zero _
      linear_combination hv

lemma signedWalkSum_binaryCutSignature_closed {V : Type*} {G : SimpleGraph V}
    (b : V → ZMod 2) (u : V) (p : G.Walk u u) :
    signedWalkSum (binaryCutSignature b) p = (p.length : ZMod 2) := by
  simp [signedWalkSum_binaryCutSignature, CharTwo.add_self_eq_zero]

lemma binaryCutSignature_eq_one_iff {V : Type*} (b : V → ZMod 2) (u v : V) :
    binaryCutSignature b s(u, v) = 1 ↔ b u = b v := by
  simp only [binaryCutSignature_mk, add_eq_left]
  constructor
  · intro h
    have hv : b v + b v = 0 := CharTwo.add_self_eq_zero _
    linear_combination h - hv
  · intro h
    rw [h]
    exact CharTwo.add_self_eq_zero _

lemma binaryCutSignature_eq_zero_iff {V : Type*} (b : V → ZMod 2) (u v : V) :
    binaryCutSignature b s(u, v) = 0 ↔ b u ≠ b v := by
  have hz : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hv := hz (binaryCutSignature b s(u, v))
  have hi := binaryCutSignature_eq_one_iff b u v
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  constructor
  · intro h0 heq
    exact h01 (h0.symm.trans (hi.mpr heq))
  · intro hne
    rcases hv with h0 | h1
    · exact h0
    · exact False.elim (hne (hi.mp h1))

end Erdos74

