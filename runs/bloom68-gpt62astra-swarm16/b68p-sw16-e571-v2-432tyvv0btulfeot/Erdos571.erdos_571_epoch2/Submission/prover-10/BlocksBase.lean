import Submission.Blocks
import Submission.Incidence

/-! # Star base case for the rational exponent induction -/

namespace Erdos571

open SimpleGraph Finset Filter

/-- The incidence relation of the star with one center and `p` leaves. -/
def baseRel (p : ℕ) : Unit → Fin p → Prop := fun _ _ => True

/-- Every vertex is reachable from the center, even when there are no leaves. -/
theorem baseRel_connected (p : ℕ) : (incidenceGraph (baseRel p)).Connected := by
  refine (connected_iff_exists_forall_reachable _).2 ⟨.inl (), ?_⟩
  rintro (⟨⟩ | i)
  · exact .rfl
  · exact Adj.reachable (by trivial)

/-- The root is the common center; the block indexed by `i` consists of its edge to leaf `i`. -/
theorem baseRel_blocks (p : ℕ) :
    Nonempty (Blocks (incidenceGraph (baseRel p)) (Fin p) Unit Unit Unit) := by
  refine ⟨{
    label := ((Equiv.refl Unit).sumCongr (Equiv.prodUnique (Fin p) Unit)).toEmbedding
    u := fun _ _ => .inl ()
    v := fun _ _ => .inr ()
    adj := fun _ _ => trivial
    edge_inj := ?_ }⟩
  rintro ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩ h
  change s((.inl () : Unit ⊕ Fin p), .inr i) = s(.inl (), .inr j) at h
  simpa using h

/-- A high-degree vertex would give a copy by sending each leaf to a distinct neighbor. -/
theorem baseRel_degree_lt_of_free {p : ℕ} {V : Type*} {G : SimpleGraph V}
    (hfree : (incidenceGraph (baseRel p)).Free G) (x : V) [Fintype (G.neighborSet x)] :
    G.degree x < p := by
  classical
  by_contra! hp
  apply hfree
  obtain ⟨f⟩ : Nonempty (Fin p ↪ G.neighborFinset x) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hp)
  have adj (i : Fin p) : G.Adj x (f i).1 := (G.mem_neighborFinset x _).mp (f i).2
  refine ⟨⟨⟨Sum.elim (fun _ => x) (fun i => (f i).1), ?_⟩, ?_⟩⟩
  · rintro (⟨⟩ | i) (⟨⟩ | j) hij
    · exact hij.elim
    · exact adj j
    · exact (adj i).symm
    · exact hij.elim
  · rintro (⟨⟩ | i) (⟨⟩ | j) he
    · rfl
    · exact ((adj j).ne he).elim
    · exact ((adj i).ne' he).elim
    · exact congrArg Sum.inr (f.injective (Subtype.ext he))

/-- The degree-sum formula yields a pointwise linear upper bound (with natural division). -/
theorem baseRel_extremalNumber_le (p n : ℕ) :
    extremalNumber n (incidenceGraph (baseRel p)) ≤ n * (p - 1) / 2 := by
  conv_lhs => rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff _ _).mpr
  intro G _ hfree
  have h : 2 * #G.edgeFinset ≤ n * (p - 1) := calc
    2 * #G.edgeFinset = ∑ x, G.degree x := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _ : Fin n, (p - 1) :=
      sum_le_sum fun x _ => Nat.le_sub_one_of_lt (baseRel_degree_lt_of_free hfree x)
    _ = _ := by simp
  omega

/-- The star gives exponent one for the upper bound at the base of the induction. -/
theorem baseRel_extremal_isBigO (p : ℕ) :
    (fun n : ℕ => (extremalNumber n (incidenceGraph (baseRel p)) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (1 : ℝ)) := by
  apply Asymptotics.IsBigO.of_bound ((p - 1 : ℕ) : ℝ)
  filter_upwards with n
  simp only [Real.rpow_one, Real.norm_natCast]
  exact_mod_cast (baseRel_extremalNumber_le p n).trans
    ((Nat.div_le_self _ _).trans_eq (Nat.mul_comm n (p - 1)))

end Erdos571
