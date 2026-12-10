import FormalConjecturesUtil
/-! # A master-edge double count for robust walks between prescribed endpoints. -/
open Finset SimpleGraph
namespace Erdos713.BoolNet
section
variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
local notation "A" => G.adjMatrix ℕ

theorem rowSum_pow_ge {d : ℕ} (hd : ∀ x, d ≤ G.degree x) (k : ℕ) (x : V) :
    d ^ k ≤ ∑ y : V, (A ^ k) x y := by
  classical
  induction k generalizing x with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    simp only [pow_succ' _ k, adjMatrix_mul_apply]
    rw [sum_comm]
    calc
      _ ≤ G.degree x * d^k := by gcongr; exact hd x
      _ = ∑ y ∈ G.neighborFinset x, d ^ k := by simp
      _ ≤ _ := sum_le_sum fun y _ => ih y

theorem pointwise_pow_le {D : ℕ} (hD : ∀ x, G.degree x ≤ D) (k : ℕ) (x y : V) :
    (A ^ (k+1)) x y ≤ D ^ k := by
  classical
  induction k generalizing x y with
  | zero => simp [adjMatrix_apply]; split <;> omega
  | succ k ih =>
    rw [pow_succ' _ (k+1), adjMatrix_mul_apply]
    calc
      _ ≤ ∑ z ∈ G.neighborFinset x, D ^ k := sum_le_sum fun z _ => ih z y
      _ = G.degree x * D ^ k := by simp
      _ ≤ _ := by rw [pow_succ']; gcongr; exact hD x

/-- Total weight of a Cartesian relation between two weighted copies of the vertex set. -/
def pairMass (u v : V → ℕ) (Bad : V → V → Prop) [DecidableRel Bad] : ℕ :=
  ∑ x, ∑ y, (if Bad x y then 1 else 0) * u x * v y

private lemma bind_sums (f : V → V → V → V → ℕ) :
     (∑ r : V, ∑ s : V, ∑ x : V, ∑ y : V, f r s x y) =
       ∑ x : V, ∑ y : V, ∑ r : V, ∑ s : V, f r s x y := by
  classical
  let F (a b : V × V) := f a.1 a.2 b.1 b.2
  calc _ = ∑ a : V × V, ∑ b : V × V, F a b := by simp [F, Fintype.sum_prod_type]
       _ = ∑ b : V × V, ∑ a : V × V, F a b := sum_comm
       _ = _ := by simp [F, Fintype.sum_prod_type]

private lemma pairMass_true (u v : V → ℕ) : pairMass u v (fun _ _ => True) =
    (∑ a : V, u a) * ∑ b : V, v b := by
  rw [Finset.sum_mul]
  simp [pairMass, Finset.mul_sum]

/-- Count an odd walk by its central edge and its two hanging walks. -/
theorem masterCount (k : ℕ) (Bad : V → V → Prop) [DecidableRel Bad] :
    (∑ r : V, ∑ s : V, A r s * pairMass ((A ^ k) r) ((A ^ k) s) Bad) =
    ∑ x : V, ∑ y : V, (if Bad x y then 1 else 0) * (A ^ (2*k+1)) x y := by
  classical
  have hw : A ^ (2*k+1) = ((A ^ k) * A) * (A ^ k) := by
    rw [show 2*k+1 = (k+1)+k by omega, pow_add, pow_succ]
  simp only [pairMass, mul_sum]
  rw [bind_sums]
  apply sum_congr rfl; intro x hx
  apply sum_congr rfl; intro y hy
  rw [hw, Matrix.mul_apply]
  simp only [Matrix.mul_apply, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl; intro s hs
  apply sum_congr rfl; intro r hr
  rw [((G.isSymm_adjMatrix (α := ℕ)).pow k).apply x r]
  ring

/-- If bad pairs receive little total mass as endpoints of long odd walks, a master
edge provides point measures with little relative bad mass. -/
theorem exists_master_edge (k C d : ℕ) (hd : ∀ x, d ≤ G.degree x)
    (Bad : V → V → Prop) [DecidableRel Bad]
    (h : C * (∑ x : V, ∑ y : V, (if Bad x y then 1 else 0) * (A ^ (2*k+1)) x y) <
      Fintype.card V * d ^ (2*k+1)) :
    ∃ r s : V, G.Adj r s ∧ C * pairMass ((A ^ k) r) ((A ^ k) s) Bad <
      (∑ a : V, (A ^ k) r a) * (∑ b : V, (A ^ k) s b) := by
  classical
  have htot : Fintype.card V * d ^ (2*k+1) ≤ ∑ x : V, ∑ y : V, (A ^ (2*k+1)) x y := by
    simpa only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] using
      sum_le_sum (s := (univ : Finset V)) (fun x _ => rowSum_pow_ge G hd (2*k+1) x)
  have hw := masterCount G k fun _ _ => True
  simp only [if_true, one_mul] at hw
  rw [← masterCount G k Bad] at h
  have hc := lt_of_lt_of_le h htot
  rw [← hw] at hc
  simp only [mul_sum] at hc
  obtain ⟨r,_,hr⟩ := exists_lt_of_sum_lt hc
  obtain ⟨s,_,hs⟩ := exists_lt_of_sum_lt hr
  by_cases hA : G.Adj r s
  · refine ⟨r,s,hA,?_⟩
    simpa only [adjMatrix_apply, hA, if_true, one_mul, pairMass_true] using hs
  · simp [adjMatrix_apply, hA] at hs
end
end Erdos713.BoolNet
