import Submission.Lower
import Submission.Ratio
import Submission.SpanUpper
import Submission.Step

/-! # Realization of a rational exponent by one bipartite graph

For each excess `β` keep a rooted template with `a` nonroots and `b` edges,
where `β = 1-a/b`, and an upper bound of order `n^(1+β)` for *every*
positive disjoint power. A single rooted edge starts the recursion. The
lower-bound construction then chooses one power, with no dependence on `n`.
-/
namespace E571
open SimpleGraph Finset Filter Asymptotics

private def seedNet : Net (Unit ⊕ Unit) Unit where
  col := Sum.elim (fun _ => false) (fun _ => true)
  src _ := .inl ()
  dst _ := .inr ()
  color_src _ := rfl
  color_dst _ := rfl
  unique := fun _ _ _ => rfl

private def seed : Tile where
  R := Unit
  U := Unit
  E := Unit
  net := seedNet
  touches _ := ⟨(),Or.inr rfl⟩
  conn := by
    rintro (⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩)
    · exact .rfl
    · exact (seedNet.edge_adj ()).reachable
    · exact (seedNet.edge_adj ()).symm.reachable
    · exact .rfl

private theorem seed_le_star (p : ℕ) :
    (seed.powerNet p).graph ≤ completeBipartiteGraph Unit (Fin p × Unit) := by
  rintro x y ⟨⟨i,e⟩,he⟩
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inr ⟨rfl,rfl⟩

/-- A graph free of the starred edge has maximum degree less than the number of leaves. -/
private theorem seed_bound (p n : ℕ) : extremalNumber n (seed.powerNet p).graph ≤ p*n := by
  classical
  rw [← Fintype.card_fin n]
  apply (extremalNumber_le_iff _ _).2
  intro G _ hf
  have hf' : (completeBipartiteGraph Unit (Fin p × Unit)).Free G :=
    fun h => hf ((show (seed.powerNet p).graph ⊑ completeBipartiteGraph Unit (Fin p × Unit) from
      ⟨Copy.ofLE _ _ (seed_le_star p)⟩).trans h)
  rw [Free, completeBipartiteGraph_isContained_iff] at hf'
  have hd (v : Fin n) : G.degree v ≤ p := by
    by_contra! hh
    obtain ⟨t,ht,he⟩ := exists_subset_card_eq (s := G.neighborFinset v) (n := p) (by simpa using hh.le)
    apply hf' ⟨{v},t,by simp,by simpa using he,?_⟩
    intro x hx y hy
    obtain rfl : x = v := by simpa using hx
    exact (G.mem_neighborFinset _ _).mp (ht hy)
  have hs : (∑ v, G.degree v) ≤ ∑ _ : Fin n, p := sum_le_sum fun v _ => hd v
  rw [G.sum_degrees_eq_twice_card_edges] at hs
  simp only [sum_const, card_univ, smul_eq_mul, Nat.mul_comm _ p] at hs
  omega

private def Certified (β : ℝ) : Prop := ∃ T : Tile,
  Fintype.card T.U ≤ Fintype.card T.E ∧
  β = 1 - (Fintype.card T.U : ℝ) / (Fintype.card T.E : ℝ) ∧
  ∀ p : ℕ, 0 < p → ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ,
    (extremalNumber n (T.powerNet p).graph : ℝ) ≤ c * (n : ℝ) ^ (1+β)

private theorem seed_certified : Certified 0 := by
  refine ⟨seed,le_rfl, ?_, ?_⟩
  · change 0 = 1 - (Fintype.card Unit : ℝ) / (Fintype.card Unit : ℝ)
    simp
  · intro p hp
    refine ⟨p, Nat.cast_pos.mpr hp, fun n => ?_⟩
    rw [add_zero,Real.rpow_one]
    exact_mod_cast seed_bound p n

private theorem certify_step (l : ℕ) (β : ℝ) (hb : 0 ≤ β) (hb' : β < 1)
    (h : Certified β) : Certified (1 / ((l:ℝ)+2-β)) := by
  obtain ⟨T, hab, hr, upper⟩ := h
  refine ⟨T.step l, ?_, ?_, ?_⟩
  · simp only [Tile.step_nodes, Tile.step_edges, Nat.add_mul, Nat.one_mul]
    omega
  · rw [hr, Tile.step_nodes, Tile.step_edges]
    push_cast
    exact (step_ratio _ _ _ Fintype.card_pos hab).symm
  · intro p hp
    obtain ⟨c,hc,hbound⟩ := (T.powerNet p).span_upper (T.power_conn hp) l hb hb' (upper p hp)
    exact ⟨c,hc,fun n => (Nat.cast_le.mpr ((T.step_sub l p).extremalNumber_le (n := n))).trans (hbound n)⟩

/-- Choose a single power via the lower bound, then use its already established upper bound. -/
private theorem realize_of_certificate {α β : ℝ} (hα : α = 1+β) (h : Certified β) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n:ℝ)^α) := by
  classical
  obtain ⟨T,hab,he,hpow⟩ := h
  obtain ⟨p,hlow⟩ := power_lower T.net.graph T.root_independent (by simpa only [Net.edge_count] using hab)
  have hExp : 2 - (Fintype.card T.U : ℝ) / (T.net.graph.edgeFinset.card : ℝ) = α := by
    rw [Net.edge_count, hα, he]
    ring
  rw [hExp] at hlow
  let H := (T.powerNet (p+1)).graph
  have hl : (fun n : ℕ => (n:ℝ)^α) =O[atTop] (fun n : ℕ => (extremalNumber n H : ℝ)) := by
    apply hlow.trans_le
    intro n
    simp only [Real.norm_natCast, Nat.cast_le]
    exact (T.lower_power_contained p).extremalNumber_le
  obtain ⟨c,_,hc⟩ := hpow (p+1) (Nat.succ_pos _)
  have hu : (fun n : ℕ => (extremalNumber n H : ℝ)) =O[atTop] (fun n : ℕ => (n:ℝ)^α) := by
    refine IsBigO.of_bound c (.of_forall fun n => ?_)
    simp only [Real.norm_natCast, hα, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) (1+β))]
    exact hc n
  let e := Fintype.equivFin (T.PowerV (p+1))
  refine ⟨_,H.map e, Colorable.map e.toEmbedding (T.powerNet (p+1)).bipartite, ?_⟩
  have hRel (n : ℕ) : extremalNumber n (H.map e) = extremalNumber n H :=
    extremalNumber_congr_right (Iso.map e H).symm
  simpa only [hRel] using (show IsTheta atTop _ _ from ⟨hu,hl⟩)

/-- The recursive step on excesses and the disjoint-power lower bound realize all rationals. -/
theorem realize (α : ℚ) (h₁ : 1 ≤ α) (h₂ : α < 2) :
    ∃ q : ℕ, ∃ G : SimpleGraph (Fin q), G.IsBipartite ∧
      IsTheta atTop (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => (n:ℝ)^(α:ℝ)) := by
  have h := all_excess Certified seed_certified certify_step (α-1) (by linarith) (by linarith)
  exact realize_of_certificate (β := ((α-1:ℚ):ℝ)) (by push_cast; ring) h

end E571
