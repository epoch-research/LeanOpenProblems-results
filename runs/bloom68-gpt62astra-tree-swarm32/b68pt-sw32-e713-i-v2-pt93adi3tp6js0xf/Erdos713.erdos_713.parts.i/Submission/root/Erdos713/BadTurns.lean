import FormalConjecturesUtil

/-! Counting the length-two turns without sufficiently many rich alternatives. -/

namespace Erdos713.BoolNet

open Finset SimpleGraph
open scoped Classical BigOperators

variable {α : Type*} [Fintype α]

/-- Finite common neighborhood, used for turn counts. -/
noncomputable def turnCN (G : SimpleGraph α) (x y : α) : Finset α :=
  (G.commonNeighbors x y).toFinset

@[simp] theorem turnCN_mem {G : SimpleGraph α} {x y z : α} :
    z ∈ turnCN G x y ↔ G.Adj x z ∧ G.Adj y z := by
  simp [turnCN, mem_commonNeighbors]

/-- Goodness of the center `u` of a turn with endpoints `a,b`. -/
def goodTurn (G : SimpleGraph α) (T : ℕ) (a u b : α) : Prop :=
  T ≤ ((turnCN G a b).filter fun v ↦ T ≤ (turnCN G u v).card).card

/-- Ordered two-walks with a bad center. -/
noncomputable def badTurnCount (G : SimpleGraph α) (T : ℕ) : ℕ :=
  ∑ a, ∑ b, ((turnCN G a b).filter fun u ↦ ¬ goodTurn G T a u b).card

/-- Charge a bad center in a large fiber to a pair `(u,v)` with small common neighborhood. -/
private noncomputable def turnCharge (G : SimpleGraph α) (T : ℕ) (ab uv : α × α) : ℕ :=
  if ab.1 ∈ turnCN G uv.1 uv.2 ∧ ab.2 ∈ turnCN G uv.1 uv.2 ∧ (turnCN G uv.1 uv.2).card < T then 1 else 0

private lemma bad_fiber_le (G : SimpleGraph α) (T : ℕ) (a b : α) :
    ((turnCN G a b).filter fun u ↦ ¬goodTurn G T a u b).card ≤
    T + ∑ uv : α × α, turnCharge G T (a,b) uv := by
  classical
  by_cases hs : (turnCN G a b).card ≤ T
  · exact le_trans (card_filter_le ..) (by omega)
  suffices hf : ((turnCN G a b).filter fun u ↦ ¬goodTurn G T a u b).card ≤
      ∑ uv : α × α, turnCharge G T (a,b) uv by omega
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (sum_le_sum_of_subset (subset_univ (turnCN G a b)))
  rw [card_filter]
  refine sum_le_sum fun u hu ↦ ?_
  split_ifs with hbad
  · exact Nat.zero_le _
  · have hex : ∃ v ∈ turnCN G a b, (turnCN G u v).card < T := by
      by_contra! hall
      apply hbad
      unfold goodTurn
      rw [filter_eq_self.mpr hall]
      omega
    obtain ⟨v,hv,hlow⟩ := hex
    have au := (turnCN_mem.mp hu).1.symm
    have av := (turnCN_mem.mp hv).1.symm
    have bu := (turnCN_mem.mp hu).2.symm
    have bv := (turnCN_mem.mp hv).2.symm
    calc
      1 = turnCharge G T (a,b) (u,v) := by simp [turnCharge,au,av,bu,bv,hlow]
      _ ≤ _ := single_le_sum (f := fun j ↦ turnCharge G T (a,b) (u,j)) (fun _ _ ↦ Nat.zero_le _) (mem_univ v)

private lemma charge_pair_le (G : SimpleGraph α) (T : ℕ) (uv : α × α) :
    (∑ ab : α × α, turnCharge G T ab uv) ≤ T^2 := by
  classical
  rcases uv with ⟨u,v⟩
  by_cases hlow : (turnCN G u v).card < T
  · simp only [turnCharge, hlow, and_true, sum_boole]
    have hset : univ.filter (fun ab : α × α ↦ ab.1 ∈ turnCN G u v ∧ ab.2 ∈ turnCN G u v) =
        (turnCN G u v) ×ˢ (turnCN G u v) := by ext; simp
    rw [hset, card_product, ←sq]
    exact Nat.pow_le_pow_left hlow.le _
  · simp [turnCharge,hlow]

/-- At most `(T+T^2)n^2` ordered two-walks have a bad center. No degree hypotheses are needed. -/
theorem badTurnCount_le (G : SimpleGraph α) (T : ℕ) :
    badTurnCount G T ≤ (T + T^2) * (Fintype.card α)^2 := by
  classical
  unfold badTurnCount
  rw [← Fintype.sum_prod_type']
  calc
    _ ≤ ∑ ab : α × α, (T + ∑ uv : α × α, turnCharge G T ab uv) :=
      sum_le_sum fun ab _ ↦ bad_fiber_le G T ab.1 ab.2
    _ = _ := sum_add_distrib
    _ = (∑ _ab : α × α, T) + ∑ uv : α × α, ∑ ab : α × α, turnCharge G T ab uv := by rw [sum_comm (f := turnCharge G T)]
    _ ≤ (∑ _ab : α × α, T) + ∑ _uv : α × α, T^2 := Nat.add_le_add_left (sum_le_sum fun uv _ ↦ charge_pair_le G T uv) _
    _ = _ := by simp; ring

end Erdos713.BoolNet
