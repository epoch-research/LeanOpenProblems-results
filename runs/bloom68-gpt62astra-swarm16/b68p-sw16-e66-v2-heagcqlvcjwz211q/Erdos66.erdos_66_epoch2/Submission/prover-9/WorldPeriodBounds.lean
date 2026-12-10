import Submission.WorldPeriod

/-! # Passing from the certified multidigit period to scalar era-pair tables

Only positional grid data are in the compatibility inputs; ordinary and marked
period sum estimates are proved here from the local certificates, not assumed.
-/
namespace Erdos66.WorldPeriod
open SyncedCarry SyncedCarry.Marked SyncedCarry.Cell Finset
noncomputable section
set_option linter.style.openClassical false
open scoped Classical

abbrev cells (I : List ℕ) (V : ℕ → Prepared) := I.map (fun j ↦ (V j).d)

structure Aligned (G : World) (i k n : ℕ) (I : List ℕ) (V : ℕ → Prepared) : Prop where
  size_eq : Marked.period (cells I V) = q G i k
  target_eq : Marked.target (cells I V) = n%q G i k
  left : ∀ u < q G i k, splitAxis (lowSize (cells I V)) u ∈ leftSet (cells I V) ↔ rawPass G i u
  right : ∀ u < q G i k, splitAxis (lowSize (cells I V)) u ∈ rightSet (cells I V) ↔ rawPass G k u
  norm : (I.map (fun j ↦ (V j).norm)).prod * (q G i k:ℝ) = (G.scale i:ℝ)*G.scale k

lemma eval_charge {G : World} {i k n : ℕ} {I : List ℕ} {V : ℕ → Prepared} (A : Aligned G i k n I V)
    (F : ℕ → ℕ → ℕ) (w : Charge)
    (hw : ∀ u<q G i k, ∀ v<q G i k, w (splitAxis (lowSize (cells I V)) u) (splitAxis (lowSize (cells I V)) v) = F u v) :
    ∑ u∈range (q G i k), full G i k n u * (F u (mate (q G i k) (n%q G i k) u):ℝ) =
      (q G i k:ℝ)*((I.map (fun j ↦ (V j).norm)).prod * wCircle (cells I V) w) := by
  rw [wCircle_eq_sum_coeff,A.size_eq,←mul_assoc,mul_comm (q G i k:ℝ),A.norm,Nat.cast_sum,mul_sum]
  apply sum_congr rfl; intro u hu
  let v := mate (q G i k) (n%q G i k) u
  have hv : v<q G i k := mate_lt (q_pos ..)
  have ha := A.left u (mem_range.mp hu); have hb := A.right v hv
  have hw' := hw u (mem_range.mp hu) v hv
  unfold coeff; rw [A.size_eq,A.target_eq]
  unfold full both
  dsimp only
  dsimp [v] at hb hw'
  simp only [ha,hb,hw']; split_ifs <;> simp

lemma full_sum {G : World} {i k n : ℕ} {I : List ℕ} {V : ℕ → Prepared} (A : Aligned G i k n I V) :
    ∑ u∈range (q G i k), full G i k n u = (q G i k:ℝ)*((I.map (fun j ↦ (V j).norm)).prod * Cell.circle (cells I V)) := by
  have h := eval_charge A (fun _ _ ↦ 1) (fun _ _ ↦ 1) (by simp)
  simpa [wCircle,Cell.circle] using h

/-- Ordinary near table normalized deviation, in the format of the interval comparison. -/
theorem full_sum_close {G : World} {i k n : ℕ} {I : List ℕ} {V : ℕ → Prepared} (A : Aligned G i k n I V)
    (δ : ℕ → ℝ) (hc : ∀ j∈I, (V j).Certified (δ j)) (hδ : (I.map δ).sum ≤ 1) :
    |(∑ u∈range (q G i k), full G i k n u) - q G i k| ≤ (2*(I.map δ).sum) * q G i k := by
  have h := Prepared.period_error I V δ hc hδ
  rw [full_sum A,←mul_sub_one,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

/-- Mark anchor within a concrete span. Placement and prep identity are to be
supplied by the canonical grid. All multiplicity/error computations are elsewhere. -/
structure Anchor (G : World) (n : ℕ) (j : ℕ) (V : ℕ → Prepared) (P S : List ℕ) (err η : ℝ) : Prop where
  good : (G.D j).Good err η
  prep : V j = Prepared.layer (n:=G.port n j) good true true (Nat.mod_lt _ (Nat.zero_lt_of_lt (G.D (j/2)).hp)) (G.radix.digit_lt n j)
  place : ∀ u : ℕ, extract (cells P V) (V j).d (splitAxis (lowSize (cells (P++j::S) V)) u) = (G.port u j,G.digit u j)

lemma one_stamp {G : World} {i k n j : ℕ} {I : List ℕ} {V : ℕ → Prepared} (A : Aligned G i k n I V)
    (δ : ℕ → ℝ) (hc : ∀ j∈I, (V j).Certified (δ j)) {P S : List ℕ} (hI : I=P++j::S) {err η : ℝ}
    (Z : Anchor G n j V P S err η) :
    ∑ u∈range (q G i k), full G i k n u * (stamp G n u (mate (q G i k) (n%q G i k) u) j:ℝ) ≤
      (q G i k:ℝ) * (2*η*(1+(G.D j).t/(G.p (j/2):ℝ)) * Real.exp ((I.map δ).sum)) := by
  subst I
  let w := fun x y ↦ heavy (G.D j) (G.digit n j) (extract (cells P V) (V j).d x) (extract (cells P V) (V j).d y)
  have hw (u v : ℕ) : w (splitAxis (lowSize (cells (P++j::S) V)) u) (splitAxis (lowSize (cells (P++j::S) V)) v) = stamp G n u v j := by
    simp only [w,stamp,Z.place]
  rw [eval_charge A _ w (fun u _ v _ ↦ hw u v)]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hr := period_rare P S j V δ hc Z.good (n:=G.port n j) (Nat.mod_lt _ (Nat.zero_lt_of_lt (G.D (j/2)).hp)) (G.radix.digit_lt n j) Z.prep
  simpa only [oneCircle,cells,List.map_append,List.map_cons,w] using hr

/-- The entire rare scalar table has small full period mass, linear in the number of
**shared** fields only: old blank lower digits and both seams add exactly no rare charge. -/
theorem rare_sum_le {G : World} {i k n : ℕ} {I : List ℕ} {V : ℕ → Prepared} (A : Aligned G i k n I V)
    (δ err η : ℕ → ℝ) (hc : ∀ j∈I, (V j).Certified (δ j))
    (hZ : ∀ j∈G.activeSlots i∩G.activeSlots k, ∃ P S, I=P++j::S ∧ Anchor G n j V P S (err j) (η j)) :
    ∑ u∈range (q G i k), rare G i k n u ≤
      (∑ j∈G.activeSlots i∩G.activeSlots k, 2*η j*(1+(G.D j).t/(G.p (j/2):ℝ))) *
          Real.exp ((I.map δ).sum) * q G i k := by
  simp only [rare,tally,Nat.cast_sum,mul_sum,sum_mul]
  rw [sum_comm (s:=range (q G i k))]
  apply sum_le_sum; intro j hj
  obtain ⟨P,S,hI,hj⟩ := hZ j hj
  simpa only [mul_comm (q G i k:ℝ)] using one_stamp A δ hc hI hj

end
end Erdos66.WorldPeriod
