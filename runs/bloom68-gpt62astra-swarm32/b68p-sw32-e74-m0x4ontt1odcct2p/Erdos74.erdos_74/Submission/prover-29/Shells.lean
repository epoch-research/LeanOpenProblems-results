import FormalConjecturesUtil

/-! A chain of covered bipartite shells in a graph with increasing odd girths after
bounded edge deletions. -/

open SimpleGraph

namespace Erdos74.Disproof

open Filter
variable {V : Type*}

theorem exists_slow_schedule (B : ℕ → ℕ) :
    ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧ ∀ i n, n ≤ B i → f n ≤ i := by
  classical
  have h : ∀ n : ℕ, ∃ i, n ≤ max i (B i) := fun n => ⟨n, le_max_left _ _⟩
  let f : ℕ → ℕ := fun n => Nat.find (h n)
  refine ⟨f, tendsto_atTop_atTop.mpr ?_, ?_⟩
  · intro k
    let M := (Finset.range k).sup (fun i => max i (B i))
    refine ⟨M + 1, fun n hn => ?_⟩
    by_contra! hlt
    have hle : max (f n) (B (f n)) ≤ M :=
      Finset.le_sup (f := fun i => max i (B i)) (Finset.mem_range.mpr hlt)
    have hspec : n ≤ max (f n) (B (f n)) := Nat.find_spec (h n)
    omega
  · intro i n hn
    exact Nat.find_min' (h n) (hn.trans (le_max_right i (B i)))

def stageRadius (i : ℕ) : ℕ := 100 * (i + 2)^4

theorem self_le_stageRadius (i : ℕ) : i ≤ stageRadius i := by
  unfold stageRadius
  ring_nf
  omega

theorem cover_le_stageRadius {i m : ℕ} (hm : m ≤ 2 * (i + 2)^2) :
    (4 * (i + 1) + 4) * (m + 1) ≤ stageRadius i := by
  calc
    _ ≤ (4 * (i + 1) + 4) * (2 * (i + 2)^2 + 1) := by gcongr
    _ ≤ _ := by unfold stageRadius; ring_nf; omega

noncomputable def edgeEndpoints (F : Finset (Sym2 V)) : Finset V := by
  classical
  exact F.biUnion Sym2.toFinset

theorem card_edgeEndpoints (F : Finset (Sym2 V)) : (edgeEndpoints F).card ≤ F.card * 2 := by
  classical
  exact Finset.card_biUnion_le_card_mul F Sym2.toFinset 2 (by
    intro e _
    rw [Sym2.card_toFinset]
    split_ifs <;> decide)

theorem left_mem_edgeEndpoints {F : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ F) :
    x ∈ edgeEndpoints F := by
  classical
  exact Finset.mem_biUnion.mpr ⟨s(x,y), h, by simp [Sym2.toFinset_mk_eq]⟩

noncomputable def centers (E : ℕ → Finset (Sym2 V)) : ℕ → Finset V := by
  classical
  exact Nat.rec (edgeEndpoints (E 0)) fun i s => s ∪ edgeEndpoints (E (i+1))

theorem centers_mono (E : ℕ → Finset (Sym2 V)) : Monotone (centers E) := by
  classical
  apply monotone_nat_of_le_succ
  intro i
  exact Finset.subset_union_left

theorem edgeEndpoints_subset_centers (E : ℕ → Finset (Sym2 V)) (i : ℕ) :
    edgeEndpoints (E i) ⊆ centers E i := by
  classical
  cases i with
  | zero => exact Finset.Subset.rfl
  | succ i => exact Finset.subset_union_right

theorem left_mem_centers {E : ℕ → Finset (Sym2 V)} {i : ℕ} {x y : V} (h : s(x,y) ∈ E i) :
    x ∈ centers E i := edgeEndpoints_subset_centers E i (left_mem_edgeEndpoints h)

theorem card_centers {E : ℕ → Finset (Sym2 V)} (hc : ∀ i, (E i).card ≤ i) (i : ℕ) :
    (centers E i).card ≤ i*(i+1) := by
  classical
  induction i with
  | zero => exact (card_edgeEndpoints (E 0)).trans (by have := hc 0; omega)
  | succ i ih =>
    calc
      _ ≤ (centers E i).card + (edgeEndpoints (E (i+1))).card := Finset.card_union_le _ _
      _ ≤ i*(i+1) + (i+1)*2 := Nat.add_le_add ih ((card_edgeEndpoints _).trans (Nat.mul_le_mul_right _ (hc _)))
      _ = _ := by ring

theorem centers_zero {E : ℕ → Finset (Sym2 V)} (hc : ∀ i, (E i).card ≤ i) : centers E 0 = ∅ :=
  Finset.card_eq_zero.mp (Nat.le_zero.mp (card_centers hc 0))

def walkBall (G : SimpleGraph V) (S : Set V) (r : ℕ) : Set V :=
  {x | ∃ z ∈ S, ∃ p : G.Walk z x, p.length ≤ r}

lemma subset_walkBall (G : SimpleGraph V) (S : Set V) (r : ℕ) : S ⊆ walkBall G S r :=
  fun x hx => ⟨x, hx, Walk.nil, Nat.zero_le r⟩

lemma walkBall_mono (G : SimpleGraph V) {S T : Set V} {r q : ℕ}
    (hS : S ⊆ T) (hr : r ≤ q) : walkBall G S r ⊆ walkBall G T q := by
  rintro x ⟨z, hz, p, hp⟩
  exact ⟨z, hS hz, p, hp.trans hr⟩

lemma walkBall_step (G : SimpleGraph V) {S T : Set V} {r : ℕ} (hS : S ⊆ T) {x y : V}
    (hx : x ∈ walkBall G S r) (hxy : G.Adj x y) : y ∈ walkBall G T (r+1) := by
  obtain ⟨z, hz, p, hp⟩ := hx
  exact ⟨z, hS hz, p.concat hxy, by simpa using Nat.add_le_add_right hp 1⟩

private lemma truncate_from (G : SimpleGraph V) {S : Set V} (E : Set (Sym2 V))
    (he : ∀ {a b : V}, s(a,b) ∈ E → a ∈ S) {x z : V}
    (p : G.Walk x z) (hz : z ∈ S) :
    ∃ a ∈ S, ∃ q : (G.deleteEdges E).Walk x a, q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨_, hz, Walk.nil, le_rfl⟩
  | @cons x y z h p ih =>
    by_cases hE : s(x,y) ∈ E
    · exact ⟨x, he hE, Walk.nil, Nat.zero_le _⟩
    · obtain ⟨a, ha, q, hq⟩ := ih hz
      exact ⟨a, ha, Walk.cons (deleteEdges_adj.mpr ⟨h, hE⟩) q, by simpa using hq⟩

lemma walkBall_transfer (G : SimpleGraph V) {S : Set V} {r : ℕ} (E : Set (Sym2 V))
    (he : ∀ {a b : V}, s(a,b) ∈ E → a ∈ S) : walkBall G S r ⊆ walkBall (G.deleteEdges E) S r := by
  rintro x ⟨z, hz, p, hp⟩
  obtain ⟨a, ha, q, hq⟩ := truncate_from G E he p.reverse hz
  exact ⟨a, ha, q.reverse, by simpa using hq.trans (p.length_reverse.le.trans hp)⟩

end Erdos74.Disproof
