import Submission.E713.MildBound

/-! # Subfamily version of the scale transfer

All counts are ordered. For `link_one` we use its division-free `square_bound`;
for `link_two` we use `lower_bound` and `upper_bound`, eliminating `E` and
canceling one factor of the positive hub scale.
The only layer required to be full is the point graph; the witness family may be
an arbitrary subset of a codegree band (in particular a common-degree selection).
-/
namespace E713.SavingProof
open Finset SimpleGraph MixedLink MildProof
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

abbrev subData (R : X → Y → Prop) (W : Finset (Pair X)) (k : ℕ) : Data X Y :=
  ⟨R,W,univ,layer (tr R) k⟩

def inc (R : X → Y → Prop) (W : Finset (Pair X)) (k : ℕ) :=
  ∑ A ∈ W, rectangles R (pool (tr R) k) A

def reach (d : Data X Y) := ∑ A ∈ d.W, ∑ V ∈ d.W, d.R A V

lemma sub_raw (R : X → Y → Prop) (W : Finset (Pair X)) (k : ℕ) :
    ∑ h, rawRow (subData R W k) h = inc R W k := by
  let d := subData R W k
  unfold inc rectangles; rw [sum_card_filter_swap]
  have ff (P : Pair Y) : (W.filter fun A ↦ crosses R A P) = d.FF P.1 P.2 := by
    ext A; simp only [mem_filter,Data.FF,mem_inter,mem_F]; unfold crosses; tauto
  simp only [ff]; rw [← sum_ite_mem_eq (pool (tr R) k), Fintype.sum_prod_type]
  apply sum_congr rfl; intro h _; apply sum_congr rfl; intro y _
  by_cases hh : (h,y) ∈ pool (tr R) k <;> simp [layer,hh,d,subData]

lemma mass_bound (R : X → Y → Prop) {n D : ℕ} (hy : Fintype.card Y ≤ n)
    (dy : ∀ y, deg (tr R) y ≤ D) (k : ℕ) : mass R k ≤ n*D^2 := calc
  _ ≤ ∑ A, code R A := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
  _ = _ := sum_code R
  _ ≤ Fintype.card Y * D^2 := by simpa using sum_le_sum (s := univ) fun y _ ↦ Nat.pow_le_pow_left (dy y) 2
  _ ≤ _ := by gcongr

lemma sub_slots {R : X → Y → Prop} {K : ℕ} {W : Finset (Pair X)} (hW : W ⊆ pool R K) :
    K*W.card ≤ mass R K := calc
  _ = ∑ _A ∈ W, K := by simp [mul_comm]
  _ ≤ ∑ A ∈ W, code R A := sum_le_sum fun A hA ↦ (mem_pool.mp (hW hA)).2.1
  _ ≤ _ := sum_le_sum_of_subset_of_nonneg hW (by simp)

lemma sub_capacity {R : X → Y → Prop} {K k : ℕ} {W : Finset (Pair X)} (hW : W ⊆ pool R K) :
    inc R W k ≤ W.card*(2*K)^2 := by
  apply sum_le_card_nsmul; intro A hA
  exact (rectangles_le ..).trans (Nat.pow_le_pow_left (mem_pool.mp (hW hA)).2.2.le _)

lemma F_bound (d : Data X Y) (h : Y) : (d.F h).card ≤ (d.row h).card^2 := by
  simpa [sq] using card_le_card (F_subset d h)

/-- Finite certificates for (4) and (6). `r` is the actual sum of the maxima,
including in the small-layer case. The choice `s=0` handles small `K`. -/
structure Transfer (n D B k K M Q r b s : ℕ) : Prop where
  retained : Q ≤ 3600*n^2 + 1100*n*D^2 + B*s
  bpos : 0 < b
  support : s ≤ n*(2*b)*(2*K)
  coarse : s^2 ≤ n*((2*k)^2*s + 14848*K*M*n*(2*k)^2)
  refined : b*s^2 ≤ n*(b*(2*k)^2*s + 7424*(2*k)^2*K*r)

theorem transfer {R : X → Y → Prop} (hf : freeRel R) {n D k K : ℕ} (hn : 0 < n)
    (hx : Fintype.card X ≤ n) (hy : Fintype.card Y ≤ n)
    (dx : ∀ x, deg R x ≤ D) (dy : ∀ y, deg (tr R) y ≤ D)
    {W : Finset (Pair X)} (hW : W ⊆ pool R K) :
    ∃ b s, Transfer n D (levels (n^2)) k K W.card (inc R W k) (reach (subData R W k)) b s := by
  by_cases hK : K < 29
  · refine ⟨1,0,⟨?_,by decide,by simp,by simp,by simp⟩⟩
    have h := sub_capacity (k := k) hW
    have hM : W.card ≤ n^2 := (card_le_univ W).trans (by simpa [sq] using Nat.mul_le_mul hx hx)
    have hc : (2*K)^2 ≤ 3600 := by exact (Nat.pow_le_pow_left (by omega : 2*K ≤ 60) 2)
    have := h.trans (Nat.mul_le_mul hM hc); rw [mul_comm (n^2)] at this; omega
  let d := subData R W k
  have cap (A) (_ : A ∈ d.W) : (d.N A).card ≤ D := (code_le_deg R A).trans (dx _)
  have slots (h : Y) : (d.F h).card ≤ n^2 :=
    (card_le_univ _).trans (by simpa [sq] using Nat.mul_le_mul hx hx)
  obtain ⟨b,hb,_,hr⟩ := retained_turns d (by positivity : 0 < n^2) cap slots
  let d' := hubLayer d b
  have bd : Bounds d' K (2*k) b := by
    refine ⟨by omega,hb,fun _ hA ↦ (mem_pool.mp (hW hA)).1,fun _ hA ↦ ?_,fun _ hh ↦ ?_,fun _ hh ↦ (mem_filter.mp hh).2.1,fun h y hh ↦ ?_⟩
    · exact ⟨(mem_pool.mp (hW hA)).2.1,(mem_pool.mp (hW hA)).2.2.le⟩
    · exact ⟨(mem_filter.mp hh).2.2.1,(mem_filter.mp hh).2.2.2.le⟩
    · rw [common_eq]; exact (mem_pool.mp hh).2.2.le
  have hH : d'.H.card ≤ n := (card_le_univ _).trans hy
  refine ⟨b,d'.S,⟨?_,hb,?_,?_,?_⟩⟩
  · have hraw : (∑ h, rawRow d h) = inc R W k := sub_raw ..
    have hmass : ∑ h, pointMass d h = mass (tr R) k := layer_point_mass R k K
    have hrow : ∑ h, (d.row h).card ≤ n*D := by
      apply (sum_le_card_nsmul _ _ _ (fun y _ ↦ dy y)).trans; simp; gcongr
    rw [hraw,hmass] at hr
    have hm := mass_bound (tr R) hx dx k
    calc
      _ ≤ _ := hr
      _ ≤ 1000*(n*D^2) + 100*D*(n*D) + levels (n^2)*d'.S := by gcongr
      _ ≤ _ := by ring_nf; omega
  · have he := hub_turn_count d b
    have hc : ∑ h ∈ hubs d b, cleanRow d h ≤ d'.H.card * ((2*K)*(2*b)) := by
      apply sum_le_card_nsmul; intro h hh
      exact (clean_le_raw d h).trans ((raw_cap d (fun A hA ↦ (bd.layer A hA).2) h).trans
        (Nat.mul_le_mul_left _ (bd.pointLayer h hh).2))
    exact he.le.trans (hc.trans ((Nat.mul_le_mul_right _ hH).trans_eq (by ring)))
  · exact (square_bound (d := d') hf bd).trans (by gcongr; exact Subset.rfl)
  · apply Nat.le_of_mul_le_mul_left (c := b) _ hb
    have lo := lower_bound (d := d') bd
    have up := upper_bound (d := d') hf bd
    change d'.E ≤ 928*(2*k)^2*K*b*reach d at up
    calc
      _ = b^2*d'.S^2 := by ring
      _ ≤ _ := lo
      _ ≤ n*(b^2*(2*k)^2*d'.S + 8*(928*(2*k)^2*K*b*reach d)) := by gcongr
      _ = _ := by ring

end
end E713.SavingProof
