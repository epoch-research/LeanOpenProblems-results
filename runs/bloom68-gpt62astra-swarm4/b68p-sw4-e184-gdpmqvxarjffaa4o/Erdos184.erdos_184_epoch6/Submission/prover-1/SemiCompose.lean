import Submission.SemiPath

/-! Composition of routes across a connected chain of labels. -/

namespace Erdos184.Semi

open SimpleGraph

open scoped Classical in
/-- Allowed vertices in reachable labels can be joined using local routes and spare crossing
edges. Along a simple label path, each visited label costs at most `L + 1`. -/
theorem via_chain {ι : Type*} {V : Type*} [Fintype ι] (J : SimpleGraph ι) (S : ι → Finset V)
    (spare : Finset V) (D : SimpleGraph V) (allowed : V → Prop) (L : ℕ)
    (within : ∀ i {u v}, u ∈ S i → v ∈ S i → allowed u → allowed v → Via D spare u v L)
    (between : ∀ i j, J.Adj i j → ∃ x ∈ S i, ∃ y ∈ S j,
      x ∈ spare ∧ y ∈ spare ∧ D.Adj x y)
    (hgood : ∀ x ∈ spare, allowed x) {i j : ι} (hij : J.Reachable i j) {u v : V}
    (hu : u ∈ S i) (hv : v ∈ S j) (hau : allowed u) (hav : allowed v) :
    Via D spare u v (Fintype.card ι * (L + 1)) := by
  have along {a b : ι} (p : J.Walk a b) : ∀ {s t : V},
      s ∈ S a → t ∈ S b → allowed s → allowed t →
      Via D spare s t ((p.length + 1) * (L + 1)) := by
    induction p with
    | nil =>
      intro s t hs ht has hat
      simpa using (within _ hs ht has hat).mono_length (Nat.le_succ L)
    | @cons a b c hab p ih =>
      intro s t hs ht has hat
      obtain ⟨x, hxa, y, hyb, hxs, hys, hxy⟩ := between a b hab
      have first := (within a hs hxa has (hgood x hxs)).append (Via.one hxy hxs) hxs
      have rest := ih hyb ht (hgood y hys) hat
      rw [Walk.length_cons, Nat.add_one_mul, Nat.add_comm (_ * _) (L + 1)]
      exact first.append rest hys
  refine hij.elim_path fun p => ?_
  exact (along p.val hu hv hau hav).mono_length
    (Nat.mul_le_mul_right (L + 1) (Nat.succ_le_of_lt p.isPath.length_lt))

end Erdos184.Semi
