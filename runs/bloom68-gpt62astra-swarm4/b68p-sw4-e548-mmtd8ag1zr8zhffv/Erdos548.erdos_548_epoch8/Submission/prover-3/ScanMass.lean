import Submission.ScanBase

/-! # Counting permutation words marked by a neighbor of the head -/

namespace Erdos548.Scan

/-- A permutation word lists all vertices of `Fin n`, each exactly once. -/
abbrev PW (n : ℕ) := {w : List (Fin n) // w.Perm (List.finRange n)}

/-- A word with a monitored vertex adjacent to its head. -/
abbrev Marked {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {z : PW n × Fin n // ∃ y, z.1.1.head? = some y ∧ G.Adj y z.2}

instance instFintypePW (n : ℕ) : Fintype (PW n) :=
  Fintype.subtype (List.finRange n).permutations.toFinset (by simp [List.mem_permutations])

noncomputable instance instFintypeMarked {n : ℕ} (G : SimpleGraph (Fin n)) : Fintype (Marked G) := by
  classical
  unfold Marked
  infer_instance

variable {n : ℕ} {G : SimpleGraph (Fin n)}

theorem pw_nodup (w : PW n) : w.val.Nodup :=
  w.property.nodup_iff.mpr (List.nodup_finRange n)

theorem marked_data (z : Marked G) :
    ∃ y, z.1.1.1.head? = some y ∧ z.1.2 ∈ z.1.1.1.tail ∧ G.Adj y z.1.2 := by
  obtain ⟨y, hy, hAdj⟩ := z.property
  refine ⟨y, hy, ?_, hAdj⟩
  obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hy
  have hx := z.1.1.property.mem_iff.mpr (List.mem_finRange z.1.2)
  rw [ht, List.mem_cons] at hx
  rw [ht, List.tail_cons]
  exact hx.resolve_left hAdj.ne.symm

theorem pw_pos (n : ℕ) : 0 < Nat.card (PW n) := by
  let : Nonempty (PW n) := ⟨⟨List.finRange n, .refl _⟩⟩
  exact Nat.card_pos

private def pwHead (hn : 0 < n) (w : PW n) : Fin n :=
  w.1.head (List.ne_nil_of_mem (w.2.mem_iff.mpr (List.mem_finRange ⟨0, hn⟩)))

private theorem head?_pwHead (hn : 0 < n) (w : PW n) : w.1.head? = some (pwHead hn w) :=
  List.head?_eq_some_head _

/-- Relabel a permutation word by the transposition of `a` and `b`. -/
private def swapPW (a b : Fin n) (w : PW n) : PW n :=
  ⟨w.1.map (Equiv.swap a b), (w.2.map (Equiv.swap a b)).trans (Equiv.swap a b).map_finRange_perm⟩

private theorem pwHead_swapPW (hn : 0 < n) (a b : Fin n) (w : PW n) :
    pwHead hn (swapPW a b w) = Equiv.swap a b (pwHead hn w) :=
  List.head_map _

private theorem swapPW_twice (a b : Fin n) (w : PW n) : swapPW a b (swapPW a b w) = w := by
  apply Subtype.ext
  simp [swapPW, List.map_map, Function.comp_def]

private theorem markedHeadAdj (hn : 0 < n) (z : Marked G) : G.Adj (pwHead hn z.1.1) z.1.2 := by
  obtain ⟨y, hy, hAdj⟩ := z.2
  rwa [show pwHead hn z.1.1 = y from List.head_of_head?_eq_some hy]

/-- Replace the head of a marked word by an arbitrary new head, recording the old head
and its monitored neighbor as a dart. Swapping the heads again recovers the marked word. -/
private def massEquiv (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    Marked G × Fin n ≃ PW n × G.Dart where
  toFun := fun (z, b) =>
    (swapPW (pwHead hn z.1.1) b z.1.1, ⟨(pwHead hn z.1.1, z.1.2), markedHeadAdj hn z⟩)
  invFun := fun (w, d) =>
    (⟨(swapPW d.fst (pwHead hn w) w, d.snd), d.fst, by
        rw [head?_pwHead hn, pwHead_swapPW, Equiv.swap_apply_right], d.adj⟩, pwHead hn w)
  left_inv := by
    rintro ⟨z, b⟩
    refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) ?_ <;>
      simp only [pwHead_swapPW, Equiv.swap_apply_left, swapPW_twice]
  right_inv := by
    rintro ⟨w, d⟩
    refine Prod.ext ?_ (SimpleGraph.Dart.ext _ _ (Prod.ext ?_ rfl)) <;>
      simp only [pwHead_swapPW, Equiv.swap_apply_right, swapPW_twice]

theorem marked_mass (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    Nat.card (Marked G) * n = Nat.card (PW n) * (2 * G.edgeSet.ncard) := by
  classical
  have hd : Nat.card G.Dart = 2 * G.edgeSet.ncard := by
    rw [Nat.card_eq_fintype_card, G.dart_card_eq_twice_card_edges, Set.ncard_eq_toFinset_card']
    rfl
  simpa only [Nat.card_prod, Nat.card_fin, hd] using Nat.card_congr (massEquiv G hn)

/-- An injection from marked words to stages paired with words bounds twice the edge count. -/
theorem edge_bound_of_marked_injective {k : ℕ} (hn : 0 < n)
    (f : Marked G → Fin k × PW n) (hf : Function.Injective f) :
    2 * G.edgeSet.ncard ≤ k * n := by
  have h : Nat.card (Marked G) ≤ k * Nat.card (PW n) := by
    simpa only [Nat.card_prod, Nat.card_fin] using Nat.card_le_card_of_injective f hf
  apply Nat.le_of_mul_le_mul_left _ (pw_pos n)
  calc
    Nat.card (PW n) * (2 * G.edgeSet.ncard) = Nat.card (Marked G) * n := (marked_mass G hn).symm
    _ ≤ (k * Nat.card (PW n)) * n := Nat.mul_le_mul_right n h
    _ = Nat.card (PW n) * (k * n) := by ac_rfl

end Erdos548.Scan
