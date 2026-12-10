import FormalConjecturesUtil

/-!# Coarse-graining finite graphs by nearly equal rows

Finite counting lemmas for the twin-clan quotient. All bounds are deterministic.
-/

namespace Erdos713.Clan
open Finset Fintype
open scoped Classical

section Packing
variable {V : Type*} [DecidableEq V]

/-- Select disjoint clans; every good center is in the larger ball of some selected
center.  This form also applies to non-metric neighborhoods. -/
theorem pack (A : Finset V) (inner outer : V → Finset V)
    (hself : ∀ a ∈ A, a ∈ outer a)
    (hnear : ∀ a ∈ A, ∀ b ∈ A, ¬ Disjoint (inner a) (inner b) → a ∈ outer b) :
    ∃ C : Finset V, C ⊆ A ∧ (C : Set V).PairwiseDisjoint inner ∧ A ⊆ C.biUnion outer := by
  classical
  let T := A.powerset.filter (fun C : Finset V => (C : Set V).PairwiseDisjoint inner)
  have hT : (∅ : Finset V) ∈ T := by simp [T]
  obtain ⟨C, hC, hm⟩ := T.exists_max_image Finset.card ⟨∅,hT⟩
  obtain ⟨hCA, hd⟩ := Finset.mem_filter.mp hC
  have hc := Finset.mem_powerset.mp hCA
  refine ⟨C,hc,hd,?_⟩
  intro a ha
  rw [Finset.mem_biUnion]
  by_contra! hn
  have hnot : a ∉ C := fun hh => hn a hh (hself a ha)
  have hinsert : insert a C ∈ T := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_powerset.mpr <| Finset.insert_subset ha hc, ?_⟩
    rw [Finset.coe_insert, Set.pairwiseDisjoint_insert]
    exact ⟨hd, fun b hb _ => not_not.mp (fun hn' => hn b hb (hnear a ha b (hc hb) hn'))⟩
  have := hm _ hinsert
  simp [Finset.card_insert_of_notMem hnot] at this

/-- Quantitative lower coverage: no mass factor depending on the number of bad centers. -/
theorem pack_size {A C : Finset V} {inner outer : V → Finset V} {lo hi : ℕ}
    (hc : C ⊆ A) (hd : (C : Set V).PairwiseDisjoint inner) (hcov : A ⊆ C.biUnion outer)
    (hlo : ∀ a ∈ A, lo ≤ (inner a).card) (hhi : ∀ a ∈ A, (outer a).card ≤ hi) :
    C.card * lo ≤ (C.biUnion inner).card ∧ A.card ≤ C.card * hi := by
  constructor
  · rw [Finset.card_biUnion hd]
    simpa using C.card_nsmul_le_sum (fun a => (inner a).card) lo fun a ha => hlo a (hc ha)
  · exact (Finset.card_le_card hcov).trans <| C.card_biUnion_le_card_mul outer hi fun a ha => hhi a (hc ha)

end Packing
section Metric
variable {V : Type*} [Fintype V]
open scoped symmDiff

/-- Integer Hamming distance between the full neighborhood rows (no injectivity
requirement: genuine twins have distance zero). -/
noncomputable def rowDiff (G : SimpleGraph V) (x z : V) : ℕ :=
  (G.neighborFinset x ∆ G.neighborFinset z).card

@[simp] theorem rowDiff_self (G : SimpleGraph V) (x : V) : rowDiff G x x = 0 := by simp [rowDiff]

theorem rowDiff_comm (G : SimpleGraph V) (x z : V) : rowDiff G x z = rowDiff G z x := by
  simp only [rowDiff, symmDiff_comm (G.neighborFinset x) (G.neighborFinset z)]

theorem rowDiff_triangle (G : SimpleGraph V) (x y z : V) :
    rowDiff G x z ≤ rowDiff G x y + rowDiff G y z :=
  (Finset.card_le_card (symmDiff_triangle (G.neighborFinset x) (G.neighborFinset y) (G.neighborFinset z))).trans
    (Finset.card_union_le _ _)

noncomputable def ball (G : SimpleGraph V) (r : ℝ) (a : V) : Finset V :=
  univ.filter (fun b => rowDiff G a b ≤ r)

@[simp] theorem mem_ball {G : SimpleGraph V} {r : ℝ} {a b : V} : b ∈ ball G r a ↔ rowDiff G a b ≤ r :=
  by simp [ball]

theorem ball_mono (G : SimpleGraph V) {r t : ℝ} (h : r ≤ t) (a : V) : ball G r a ⊆ ball G t a :=
  fun _ hb => mem_ball.mpr ((mem_ball.mp hb).trans h)

theorem ball_diameter {G : SimpleGraph V} {r : ℝ} {a x z : V}
    (hx : x ∈ ball G r a) (hz : z ∈ ball G r a) : (rowDiff G x z : ℝ) ≤ 2*r := by
  have ht : (rowDiff G x z : ℝ) ≤ rowDiff G x a + rowDiff G a z := by exact_mod_cast rowDiff_triangle G x a z
  rw [rowDiff_comm G x a] at ht
  linarith [mem_ball.mp hx, mem_ball.mp hz]

/-- The packing with explicit multiplicative errors. Its cardinality bound controls the
new vertex count independently of the size of the ambient disorder. -/
theorem graph_pack (G : SimpleGraph V) (A : Finset V) {ε K r : ℝ}
    (he₀ : 0 ≤ ε) (he₁ : ε ≤ 1/2) (hK : 0 ≤ K) (hr : 0 ≤ r)
    (hA : (1-ε)*Fintype.card V ≤ A.card)
    (hlo : ∀ a ∈ A, (1-ε)*K ≤ (ball G r a).card)
    (hhi : ∀ a ∈ A, ((ball G (2*r) a).card : ℝ) ≤ (1+ε)*K) :
    ∃ C : Finset V, C ⊆ A ∧ (C : Set V).PairwiseDisjoint (ball G r) ∧ A ⊆ C.biUnion (ball G (2*r)) ∧
      (∀ c ∈ C, (1-ε)*K ≤ (ball G r c).card ∧ ((ball G r c).card : ℝ) ≤ (1+ε)*K) ∧
      (1-2*ε)*Fintype.card V ≤ K*C.card ∧ K*C.card ≤ (1+2*ε)*Fintype.card V ∧
      (1-3*ε)*Fintype.card V ≤ (C.biUnion (ball G r)).card := by
  obtain ⟨C, hc, hd, hout⟩ := pack A (ball G r) (ball G (2*r)) (by simp [hr]) (by
    intro a _ b _ h
    obtain ⟨x,hx,hx'⟩ := Finset.not_disjoint_iff.mp h
    apply mem_ball.mpr
    apply ball_diameter (a := x)
    · rw [mem_ball, rowDiff_comm]; exact mem_ball.mp hx'
    · rw [mem_ball, rowDiff_comm]; exact mem_ball.mp hx)
  have hsmall : ∀ c ∈ C, (1-ε)*K ≤ (ball G r c).card ∧ ((ball G r c).card : ℝ) ≤ (1+ε)*K := by
    refine fun c h => ⟨hlo c (hc h), ?_⟩
    apply le_trans _ (hhi c (hc h))
    exact_mod_cast Finset.card_le_card (ball_mono G (r := r) (t := 2*r) (by linarith) c)
  have cl : (1-ε)*(K*C.card) ≤ (C.biUnion (ball G r)).card := by
    rw [Finset.card_biUnion hd,Nat.cast_sum]
    simpa [mul_comm, mul_left_comm, mul_assoc] using C.card_nsmul_le_sum
      (fun c => ((ball G r c).card : ℝ)) ((1-ε)*K) fun c h => (hsmall c h).1
  have ch : (1-ε)*Fintype.card V ≤ (1+ε)*(K*C.card) := by
    apply hA.trans
    calc
      _ ≤ ((C.biUnion (ball G (2*r))).card : ℝ) := by exact_mod_cast Finset.card_le_card hout
      _ ≤ ∑ c ∈ C, ((ball G (2*r) c).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ _ := by simpa [mul_comm,mul_left_comm,mul_assoc] using C.sum_le_card_nsmul
                    (fun c => ((ball G (2*r) c).card : ℝ)) ((1+ε)*K) fun c h => hhi c (hc h)
  have un : ((C.biUnion (ball G r)).card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ _
  have n₀ : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have ht : 0 ≤ K * C.card := mul_nonneg hK (Nat.cast_nonneg _)
  have hneg : 0 ≤ 1-ε := by linarith
  have hloC : (1-2*ε)*Fintype.card V ≤ K*C.card := by
    calc
      _ ≤ (1-ε)*((1-ε)*Fintype.card V) := by nlinarith [mul_nonneg (sq_nonneg ε) n₀]
      _ ≤ (1-ε)*((1+ε)*(K*C.card)) := mul_le_mul_of_nonneg_left ch hneg
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg ε) ht]
  refine ⟨C,hc,hd,hout,hsmall,hloC,?_,?_⟩
  · calc
      _ ≤ (1+2*ε)*((1-ε)*(K*C.card)) := by
        nlinarith [mul_nonneg (mul_nonneg he₀ (show 0 ≤ 1-2*ε by linarith)) ht]
      _ ≤ _ := mul_le_mul_of_nonneg_left (cl.trans un) (by linarith)
  · calc
      _ ≤ (1-ε)*((1-2*ε)*Fintype.card V) := by nlinarith [mul_nonneg (sq_nonneg ε) n₀]
      _ ≤ (1-ε)*(K*C.card) := mul_le_mul_of_nonneg_left hloC hneg
      _ ≤ _ := cl

end Metric
section Induced
variable {V : Type*} [Fintype V]

/-- The deletion budget for the unassigned vertices. `interedges U U` counts ordered
incidences even when `U` overlaps itself. -/
theorem count_arcs (G : SimpleGraph V) (s : Finset V) :
    (G.interedges s univ).card = ∑ x ∈ s, G.degree x := by
  classical
  rw [SimpleGraph.interedges,Rel.interedges_eq_biUnion,Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.card_map]
    change (Finset.univ.filter (fun y => G.Adj x y)).card = (G.neighborFinset x).card
    congr 1; ext y; simp
  · intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro z hzx hzy
    obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hzx
    obtain ⟨b,_,hb⟩ := Finset.mem_map.mp hzy
    exact hxy (congrArg Prod.fst (ha.trans hb.symm))

omit [Fintype V] in
theorem count_arcs_comm (G : SimpleGraph V) (s t : Finset V) :
    (G.interedges s t).card = (G.interedges t s).card :=
  by let _i : Std.Symm G.Adj := G.symm; exact Rel.card_interedges_comm (r := G.Adj) _ _

theorem restrict_arcs (G : SimpleGraph V) (U : Finset V) {D : ℝ} (hD : ∀ x, (G.degree x : ℝ) ≤ D) :
    (2 : ℝ) * G.edgeFinset.card ≤ (G.interedges U U).card + 2*(Uᶜ.card * D) := by
  classical
  have hu : G.interedges univ univ ⊆ G.interedges U U ∪ (G.interedges Uᶜ univ ∪ G.interedges univ Uᶜ) := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨_,_,he⟩ := G.mem_interedges_iff.mp hxy
    by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp [G.mem_interedges_iff,hx,hy,he]
  have hcc := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  have hcc' := Finset.card_union_le (G.interedges Uᶜ univ) (G.interedges univ Uᶜ)
  rw [← count_arcs_comm G Uᶜ univ] at hcc'
  have hmax : ((G.interedges Uᶜ univ).card : ℝ) ≤ Uᶜ.card * D := by
    rw [count_arcs, Nat.cast_sum]
    simpa using Uᶜ.sum_le_card_nsmul (fun x => (G.degree x : ℝ)) D fun x _ => hD x
  have he : 2 * G.edgeFinset.card ≤ (G.interedges U U).card + 2 * (G.interedges Uᶜ univ).card := by
    rw [← G.sum_degrees_eq_twice_card_edges, ← count_arcs]; omega
  exact (show (2:ℝ) * G.edgeFinset.card ≤ (G.interedges U U).card + 2 * (G.interedges Uᶜ univ).card by exact_mod_cast he).trans (by linarith)

end Induced
end Erdos713.Clan
