import Submission.RealScheme

/-! The single edge rooted at one endpoint realizes the initial scheme. Its powers
are stars, so forbidding one bounds every vertex degree. -/

namespace Erdos571.Rooted

open SimpleGraph Fintype Filter Asymptotics

private def rootedEdge : OG (Unit ⊕ Unit) Unit where
  l _ := .inl ()
  r _ := .inr ()
  side := Sum.elim (fun _ => false) (fun _ => true)
  hl _ := rfl
  hr _ := rfl
  inj := fun _ _ _ => Subsingleton.elim _ _

private theorem edge_touches : rootedEdge.Touches := fun _ => Or.inr ⟨(), rfl⟩

private theorem edge_blow (t : ℕ) :
    (rootedEdge.blow (Fin t) edge_touches).G = completeBipartiteGraph Unit (Fin t × Unit) := by
  rw [← fromEdgeSet_edgeSet (completeBipartiteGraph Unit (Fin t × Unit)),
    edgeSet_completeBipartiteGraph]
  apply congrArg fromEdgeSet
  ext e
  constructor
  · rintro ⟨⟨z, ⟨⟩⟩, rfl⟩
    exact ⟨((), (z, ())), rfl⟩
  · rintro ⟨⟨⟨⟩, z, ⟨⟩⟩, rfl⟩
    exact ⟨(z, ()), rfl⟩

private theorem star_ex_le (t n : ℕ) :
    extremalNumber n (completeBipartiteGraph Unit (Fin t × Unit)) ≤ t * n := by
  classical
  nth_rw 1 [← card_fin n]
  apply (extremalNumber_le_iff _ _).2
  intro G _ hfree
  have hdeg (v : Fin n) : G.degree v < t := by
    by_contra! h
    obtain ⟨s, hs, hc⟩ := Finset.exists_subset_card_eq
      (show t ≤ (G.neighborFinset v).card from h)
    apply hfree
    apply completeBipartiteGraph_isContained_iff.2
    refine ⟨{v}, s, by simp, by simpa using hc, ?_⟩
    intro x hx y hy
    have : x = v := by simpa using hx
    subst x
    exact (G.mem_neighborFinset v y).mp (hs hy)
  calc
    G.edgeFinset.card ≤ 2 * G.edgeFinset.card := by omega
    _ = ∑ v, G.degree v := G.sum_degrees_eq_twice_card_edges.symm
    _ ≤ ∑ _v : Fin n, t := Finset.sum_le_sum fun v _ => (hdeg v).le
    _ = t * n := by simp [Nat.mul_comm]

/-- The base scheme consists of one edge with exactly one rooted endpoint. -/
theorem base_scheme : Scheme 1 1 := by
  refine ⟨Unit, Unit, Unit, inferInstance, inferInstance, inferInstance, rootedEdge,
    edge_touches, by simp, by simp, ?_⟩
  intro t ht
  refine ⟨_, _, inferInstance, inferInstance, rootedEdge.blow (Fin t) edge_touches,
    ⟨(⟨0, ht⟩, ())⟩, ?_, ⟨⟨.refl _, .refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩⟩, ?_⟩
  · rw [edge_blow]
    apply Connected.of_isUniversal (v := Sum.inl ())
    rintro (⟨⟩ | w) hn
    · exact (hn rfl).elim
    · simp
  · simp only [edge_blow, Nat.cast_one, div_one, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]
    apply isBigO_of_le' (c := (t : ℝ)) atTop
    intro n
    simpa only [Real.norm_natCast] using
      (show (extremalNumber n _ : ℝ) ≤ (t : ℝ) * n from by exact_mod_cast star_ex_le t n)

end Erdos571.Rooted
