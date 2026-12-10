import Submission.PathCapAdmissible
import Submission.PathCapRaw
import Submission.PathCapCount

/-! # Orientation-free descent from raw ample observations

There is no hypothesis about admissibility of a raw witnessing path or of
any of its alternatives. Proper obstructions are counted on their native
length scale and extended on both sides. The loss in `descentScale` does
not depend on the threshold schedule, so there is no circular choice.
-/
namespace E571.PathCap
open Finset SimpleGraph
noncomputable section
variable {n j d K L D : ℕ} {H : Host n}

/-- The recursively defined, endpoint-closed heavy family at each length. -/
def obstructions (H : Host n) (T : ℕ → ℕ) (k : ℕ) := heavyPart (admissible H T k) (T k)

lemma obstructions_heavy (H : Host n) (T : ℕ → ℕ) (k : ℕ) : Heavy (obstructions H T k) (T k) :=
  heavy_heavyPart _ _

lemma obstructions_onePin (H : Host n) (T : ℕ → ℕ) (k : ℕ) : OnePin (obstructions H T k) (pinBudget T k) :=
  (admissible_onePin H T k).mono (filter_subset ..)

open scoped Classical in
theorem card_with_window_in (degree : ∀ x, H.G.degree x ≤ D) (O : Finset (Path H j)) {a k : ℕ}
    (h : a+k ≤ j) (W : Finset (Path H k)) (maps : ∀ p ∈ O, Path.window a k h p ∈ W) :
    #O ≤ #W * D^(j-k) := by
  classical
  apply card_le_fibers O (Path.window a k h) W maps; intro v _
  have bound := card_fixed_interval degree (fiber O (Path.window a k h) v) (a := a) (b := a+k) (by omega) h (by
    intro p hp q hq; exact (Path.window_eq_iff h).mp ((mem_fiber.mp hp).2.trans (mem_fiber.mp hq).2.symm))
  simpa only [show a+(j-(a+k)) = j-k by omega] using bound

open scoped Classical in
/-- Every inadmissible path extends an actual heavy admissible proper window.
There are at most `j+1` placements of a window of a given length. -/
theorem inadmissible_count (degree : ∀ x, H.G.degree x ≤ D) (T : ℕ → ℕ) (j : ℕ) :
    #(allPaths H j \ admissible H T j) ≤ (j+1) * ∑ k ∈ Ico 2 j, #(obstructions H T k) * D^(j-k) := by
  classical
  let hit (k a : ℕ) : Finset (Path H j) := if h : a+k ≤ j then
    (allPaths H j).filter (fun p => Path.window a k h p ∈ obstructions H T k) else ∅
  have cover : allPaths H j \ admissible H T j ⊆ (Ico 2 j).biUnion (fun k => (range (j+1)).biUnion (hit k)) := by
    intro p hp; obtain ⟨hr,hp'⟩ := mem_sdiff.mp hp
    rw [mem_admissible] at hp'; push Not at hp'
    obtain ⟨k,hk,hkj,a,hak,bad⟩ := hp'
    have mem : p ∈ hit k a := by
      unfold hit; rw [dif_pos hak,mem_filter]; exact ⟨hr,bad⟩
    exact mem_biUnion.mpr ⟨k,mem_Ico.mpr ⟨hk,hkj⟩,mem_biUnion.mpr ⟨a,mem_range.mpr (by omega),mem⟩⟩
  have bound (k a : ℕ) : #(hit k a) ≤ #(obstructions H T k) * D^(j-k) := by
    dsimp only [hit]; split_ifs with h
    · apply card_with_window_in degree _ h; exact fun _ hp => (mem_filter.mp hp).2
    · simp
  calc
    _ ≤ _ := (card_le_card cover).trans card_biUnion_le
    _ ≤ ∑ k ∈ Ico 2 j, ∑ _ ∈ range (j+1), #(obstructions H T k)*D^(j-k) :=
      sum_le_sum fun k _ => card_biUnion_le.trans (sum_le_sum fun a _ => bound k a)
    _ = _ := by simp [mul_sum]

def lossScale (K L j c : ℕ) := L * (1 + c*(j+1)^2) * (K+1)^j

def descentScale (K L j : ℕ) := lossScale K L j 2

open scoped Classical in
private lemma descend_count (hd : 0 < d) (reg : H.Regular d K) (hj : 2 ≤ j) (T : ℕ → ℕ)
    (O : Finset (Path H j)) (dense : n*d^j ≤ L*#O) {c : ℕ}
    (count : #O ≤ #(obstructions H T j) + c*#(allPaths H j \ admissible H T j)) :
    ∃ k, 2 ≤ k ∧ k ≤ j ∧ n*d^k ≤ lossScale K L j c * #(obstructions H T k) := by
  classical
  let D := (K+1)*d
  have degree (x) : H.G.degree x ≤ D := (reg x).2.trans (by dsimp [D]; gcongr; omega)
  let w (k : ℕ) := #(obstructions H T k) * D^(j-k)
  obtain ⟨k,hk,most⟩ := exists_max_image (Icc 2 j) w ⟨j,mem_Icc.mpr ⟨hj,le_rfl⟩⟩
  obtain ⟨hk₂,hkj⟩ := mem_Icc.mp hk
  have top : #(obstructions H T j) ≤ w k := by simpa only [w,Nat.sub_self,pow_zero,mul_one] using most j (mem_Icc.mpr ⟨hj,le_rfl⟩)
  have sumBound : (∑ i ∈ Ico 2 j, w i) ≤ (j+1)*w k := calc
    _ ≤ #(Ico 2 j)*w k := sum_le_card_nsmul _ _ _ fun i hi => most i (mem_Icc.mpr ⟨(mem_Ico.mp hi).1,(mem_Ico.mp hi).2.le⟩)
    _ ≤ _ := Nat.mul_le_mul_right _ (by rw [Nat.card_Ico]; omega)
  have loss := (inadmissible_count degree T j).trans (Nat.mul_le_mul_left _ sumBound)
  have obs : #O ≤ (1+c*(j+1)^2)*w k := calc
    #O ≤ _ := count
    _ ≤ w k + c*((j+1)*((j+1)*w k)) := Nat.add_le_add top (Nat.mul_le_mul_left c loss)
    _ = _ := by ring
  refine ⟨k,hk₂,hkj,Nat.le_of_mul_le_mul_left (c := d^(j-k)) ?_ (pow_pos hd _)⟩
  calc
    d^(j-k)*(n*d^k) = n*d^j := by rw [show d^(j-k)*(n*d^k) = n*(d^(j-k)*d^k) by ring,← pow_add,Nat.sub_add_cancel hkj]
    _ ≤ L*((1+c*(j+1)^2)*w k) := dense.trans (Nat.mul_le_mul_left _ obs)
    _ = d^(j-k)*(L*(1+c*(j+1)^2)*(K+1)^(j-k)*#(obstructions H T k)) := by dsimp [w,D]; rw [mul_pow]; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.sub_le ..))))

/-- Many raw paths at ample tuples imply a dense admissible-heavy test,
without naming a side and without assuming smaller obstructions negligible.
The raw budget `m` may be anything at least `2*T j`. -/
theorem dense_obstruction (hd : 0 < d) (reg : H.Regular d K) (hj : 2 ≤ j) (T : ℕ → ℕ)
    (O : Finset (Path H j)) (dense : n*d^j ≤ L*#O) {m : ℕ} (hm : 2*T j ≤ m)
    (raw : ∀ p ∈ O, Ample H j m (p.pt 0) (p.pt j)) :
    ∃ k, 2 ≤ k ∧ k ≤ j ∧ n*d^k ≤ descentScale K L j * #(obstructions H T k) :=
  descend_count hd reg hj T O dense (raw_comparison _ O (fun p hp => hm.trans_lt (ample_card hj (raw p hp))))

/-- With exactly the same raw and admissible threshold one still gets density
at some length. The loss in this variant can depend on the last threshold. -/
theorem dense_obstruction_exact (hd : 0 < d) (reg : H.Regular d K) (hj : 2 ≤ j) (T : ℕ → ℕ)
    (O : Finset (Path H j)) (dense : n*d^j ≤ L*#O)
    (raw : ∀ p ∈ O, Ample H j (T j) (p.pt 0) (p.pt j)) :
    ∃ k, 2 ≤ k ∧ k ≤ j ∧ n*d^k ≤ lossScale K L j (T j+1) * #(obstructions H T k) :=
  descend_count hd reg hj T O dense (raw_comparison_exact _ O (fun p hp => ample_card hj (raw p hp)))

/-- In an induction in which the shorter path obstructions are already
negligible, the dense heavy family is at the *original* length. -/
theorem dense_obstruction_at_length (hd : 0 < d) (reg : H.Regular d K) (hj : 2 ≤ j) (T : ℕ → ℕ)
    (O : Finset (Path H j)) (dense : n*d^j ≤ L*#O) {m : ℕ} (hm : 2*T j ≤ m)
    (raw : ∀ p ∈ O, Ample H j m (p.pt 0) (p.pt j))
    (small : ∀ k, 2 ≤ k → k < j → descentScale K L j * #(obstructions H T k) < n*d^k) :
    n*d^j ≤ descentScale K L j * #(obstructions H T j) := by
  obtain ⟨k,hk,hkj,count⟩ := dense_obstruction hd reg hj T O dense hm raw
  obtain h|rfl := hkj.lt_or_eq; exacts [((small k hk h).not_ge count).elim,count]

end
end E571.PathCap
