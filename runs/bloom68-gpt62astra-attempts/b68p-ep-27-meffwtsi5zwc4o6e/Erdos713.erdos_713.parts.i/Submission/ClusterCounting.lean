import Submission.ClusterBasic
import Submission.WedgeCap

/-! Bounds independent of the host order: large types and types without joint supply cost
only a bounded number of rows. -/
namespace E713.Cluster
open Finset SimpleGraph Gate Filter
open scoped Classical
noncomputable section
variable {n k : ℕ} {G : SimpleGraph (Fin n)}

theorem in_crowded {W : Finset (Fin n)} {x : Fin n} : x ∈ Wedge.crowded G k W ↔ s k ≤ (nb G x ∩ W).card := by
  simp only [Wedge.crowded,mem_filter,mem_univ,true_and]
  apply iff_of_eq; congr 2; ext; simp

/-- Counting the incidences between `W` and the neighbours of `b` in both directions. -/
theorem incidence_bound (free : (graph k).Free G) (b : Fin n) (W : Finset (Fin n)) :
    ∑ w ∈ W, co G b w ≤ (nb G b).card * s k + W.card * (2^W.card * h k) := by
  let A := nb G b
  let Q := Wedge.crowded G k W
  have left (w : Fin n) : A.filter (G.Adj w) = nb G b ∩ nb G w := by ext; simp [A]
  have right (y : Fin n) : W.filter (fun w => G.Adj w y) = nb G y ∩ W := by
    ext w; simp [and_comm, G.adj_comm w y]
  have flip := Wedge.flip_count W A G.Adj
  simp_rw [left, right] at flip
  simp_rw [co_eq (G := G)]
  change ∑ w ∈ W, (nb G b ∩ nb G w).card ≤ A.card * s k + _
  rw [flip]
  have hp (y : Fin n) : (nb G y ∩ W).card ≤ s k + (if y ∈ Q then W.card else 0) := by
    split_ifs with hy
    · exact (card_le_card inter_subset_right).trans (Nat.le_add_left ..)
    · have small : ¬ s k ≤ (nb G y ∩ W).card := fun h => hy ((in_crowded).mpr h)
      omega
  have hq : (A.filter (· ∈ Q)).card ≤ 2^W.card * h k :=
    (card_le_card (fun y hy => (mem_filter.mp hy).2 : A.filter (· ∈ Q) ⊆ Q)).trans (Wedge.crowded_le free W)
  calc _ ≤ ∑ y ∈ A, (s k + (if y ∈ Q then W.card else 0)) := sum_le_sum fun y _ => hp y
       _ = A.card * s k + W.card * (A.filter (· ∈ Q)).card := by simp [sum_add_distrib,filter_mem_eq_inter,mul_comm]
       _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ hq) _

/-- The macro ball is bounded at fixed `k,K,τ`. The distinguished vertex `b` need
not pass the codegree threshold and is removed before sampling. -/
theorem bounded_macro (k : ℕ) {K τ : ℝ} (hτ : 0 < τ) : ∃ M : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ G : SimpleGraph (Fin n), (graph k).Free G →
      (∀ x, ((nb G x).card : ℝ) ≤ K*Real.sqrt n) → ∀ b, (near G τ b).card ≤ M := by
  -- Choose m beyond twice the incidence slope, with a full unit of slack.
  let slope := (s k : ℝ)*K
  obtain ⟨m,hm⟩ := exists_nat_ge ((max slope (2*slope)+1)/τ)
  have margin : slope + 1 ≤ (m : ℝ)*τ := by
    linarith only [le_max_left slope (2*slope),(div_le_iff₀ hτ).mp hm]
  dsimp only [slope] at margin
  have grow : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨m,?_⟩
  filter_upwards [grow.eventually_gt_atTop ((m * (2^m * h k) : ℕ) : ℝ)] with n hn G free deg b
  by_contra! big
  have he : m ≤ ((near G τ b).erase b).card := by
    have := card_erase_add_one (s := near G τ b) (a := b) (in_near.mpr (Or.inl rfl))
    omega
  obtain ⟨W,sub,hw⟩ := exists_subset_card_eq he
  have low (w) (hmem : w ∈ W) : τ*Real.sqrt n ≤ (co G b w : ℝ) := by
    obtain ⟨hne,hnear⟩ := mem_erase.mp (sub hmem)
    simpa only [Fintype.card_fin] using ((in_near.mp hnear).resolve_left hne)
  have lo := sum_le_sum low
  simp only [sum_const,nsmul_eq_mul,hw] at lo
  have hi := incidence_bound free b W
  rw [hw] at hi
  have hi' : ∑ w ∈ W, (co G b w : ℝ) ≤ (nb G b).card * (s k : ℝ) + (m * (2^m * h k) : ℕ) := by exact_mod_cast hi
  nlinarith only [lo,hi',mul_le_mul_of_nonneg_right margin (Real.sqrt_nonneg (n : ℝ)),
    mul_le_mul_of_nonneg_right (deg b) (Nat.cast_nonneg (α := ℝ) (s k)),hn]

/-- The union of the common neighbourhoods of all under-supplied subsets of `B`. -/
def thin (G : SimpleGraph (Fin n)) (k : ℕ) (B : Finset (Fin n)) :=
  B.powerset.biUnion (fun S => if (Quotient.joint G S).card ≤ h k then Quotient.joint G S else ∅)

theorem thin_le (G : SimpleGraph (Fin n)) (k : ℕ) (B : Finset (Fin n)) :
    (thin G k B).card ≤ 2^B.card * h k := by
  unfold thin
  calc _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _ ∈ B.powerset, h k := sum_le_sum fun S _ => by split_ifs with hs <;> simp [*]
       _ = _ := by simp

theorem supply_of_not_thin {B : Finset (Fin n)} {x : Fin n} (hx : x ∉ thin G k B) :
    h k < (Quotient.joint G (nb G x ∩ B)).card := by
  by_contra! small
  apply hx; apply mem_biUnion.mpr
  refine ⟨nb G x ∩ B,mem_powerset.mpr inter_subset_right,?_⟩
  rw [if_pos small]; exact in_joint.mpr fun w hw => (Wedge.mem_nb.mp (mem_inter.mp hw).1).symm

end
end E713.Cluster
