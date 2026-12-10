import FormalConjecturesUtil

namespace E74
open Filter SimpleGraph

/-- A diverging function which stays within budget `k` throughout its kth test. -/
theorem exists_slow (B : ℕ → ℕ) : ∃ f : ℕ → ℕ, Tendsto f atTop atTop ∧
    ∀ k n : ℕ, n ≤ B k → f n ≤ k := by
  classical
  have ex (n : ℕ) : ∃ k : ℕ, n ≤ B k + k := ⟨n, Nat.le_add_left n (B n)⟩
  let f (n : ℕ) := Nat.find (ex n)
  refine ⟨f, tendsto_atTop.2 ?_, fun k n hn ↦ Nat.find_min' (ex n) (by omega : n ≤ B k + k)⟩
  intro b
  let M := (Finset.range b).sup (fun i ↦ B i + i)
  filter_upwards [eventually_ge_atTop (M + 1)] with n hn
  by_contra! h
  have hs : n ≤ B (f n) + f n := Nat.find_spec (ex n)
  have hm : B (f n) + f n ≤ M := Finset.le_sup (f := fun i ↦ B i + i) (Finset.mem_range.mpr h)
  omega

variable {V : Type*}

noncomputable def endpoints (E : Finset (Sym2 V)) : Finset V := by
  classical exact E.biUnion Sym2.toFinset

@[simp] theorem mem_endpoints {E : Finset (Sym2 V)} {x : V} :
    x ∈ endpoints E ↔ ∃ e ∈ E, x ∈ e := by
  classical simp [endpoints]

lemma endpoints_left {E : Finset (Sym2 V)} {x y : V} (h : s(x,y) ∈ E) : x ∈ endpoints E :=
  mem_endpoints.mpr ⟨_, h, Sym2.mem_mk_left _ _⟩

lemma card_endpoints_le (E : Finset (Sym2 V)) : (endpoints E).card ≤ 2 * E.card := by
  classical
  calc
    (endpoints E).card ≤ ∑ e ∈ E, e.toFinset.card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E, 2 := Finset.sum_le_sum fun e _ => by
      rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

/-- Follow a walk until it either ends, or encounters a deleted edge. -/
theorem fault_prefix {G : SimpleGraph V} (E : Finset (Sym2 V)) {x y : V} (p : G.Walk x y) :
    ∃ z, (z = y ∨ z ∈ endpoints E) ∧
      ∃ q : (G.deleteEdges (E : Set _)).Walk x z, q.length ≤ p.length := by
  classical
  induction p with
  | nil => exact ⟨_, Or.inl rfl, .nil, le_rfl⟩
  | @cons x y z ha p ih =>
    by_cases he : s(x,y) ∈ E
    · exact ⟨x, Or.inr (endpoints_left he), .nil, Nat.zero_le _⟩
    · obtain ⟨w, hw, q, hq⟩ := ih
      exact ⟨w, hw, .cons (deleteEdges_adj.mpr ⟨ha, he⟩) q, Nat.succ_le_succ hq⟩

noncomputable def prefixCenters (T : ℕ → Finset V) (i : ℕ) : Finset V := by
  classical exact (Finset.range (i + 1)).biUnion T

theorem mem_prefixCenters_iff (T : ℕ → Finset V) {i : ℕ} {v : V} :
    v ∈ prefixCenters T i ↔ ∃ j ≤ i, v ∈ T j := by
  classical simp [prefixCenters]

theorem prefixCenters_card (T : ℕ → Finset V) (hT : ∀ j, (T j).card ≤ 2*j) (i : ℕ) :
    (prefixCenters T i).card ≤ 2*(i+1)^2 := by
  classical
  calc
    (prefixCenters T i).card ≤ ∑ j ∈ Finset.range (i+1), (T j).card := Finset.card_biUnion_le
    _ ≤ ∑ _j ∈ Finset.range (i+1), 2*i := Finset.sum_le_sum fun j hj => (hT j).trans <|
      Nat.mul_le_mul_left _ (by simpa [Nat.lt_succ_iff] using hj)
    _ ≤ 2*(i+1)^2 := by simp; nlinarith [Nat.zero_le i]
end E74
