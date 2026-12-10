import Submission.E713.MildRectangles

/-! # The two richness tests and the last dyadic selection

`retained_turns` applies to *any* choice of point graph and witness family.
It compares a count before both tests with precisely `Data.S` after changing
only `H`. The additive errors pay separately for the two tests. -/
namespace E713.MildProof
open Finset SimpleGraph MixedLink
open scoped Classical
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y]

def rawRow (d : Data X Y) (h : Y) := ∑ y, if d.I.Adj h y then (d.FF h y).card else 0
def pointMass (d : Data X Y) (h : Y) := ∑ y, if d.I.Adj h y then (d.common h y).card else 0
def cleanRow (d : Data X Y) (h : Y) := ∑ y, if d.I.Adj h y ∧ 1000*(d.common h y).card ≤
  (d.FF h y).card then (d.FF h y).card else 0

def rich (d : Data X Y) (h : Y) := 100*(d.row h).card ≤ (d.F h).card
def hubs (d : Data X Y) (b : ℕ) := univ.filter fun h ↦ rich d h ∧ band b (d.F h).card
def hubLayer (d : Data X Y) (b : ℕ) : Data X Y := { d with H := hubs d b }

lemma ff_filter (d : Data X Y) (h y : Y) : d.FF h y = (d.F h).filter fun A ↦ y ∈ d.N A := by
  ext; simp only [Data.FF,mem_inter,mem_filter,mem_F]; tauto

lemma ff_slots (d : Data X Y) (h : Y) : ∑ y, (d.FF h y).card = ∑ A ∈ d.F h, (d.N A).card := by
  simp_rw [ff_filter]
  convert! sum_card_filter_swap univ (d.F h) (fun y A ↦ y ∈ d.N A) using 1
  · congr!
  · simp [Data.N]

lemma raw_cap (d : Data X Y) {D : ℕ} (cap : ∀ A ∈ d.W, (d.N A).card ≤ D) (h : Y) :
    rawRow d h ≤ D * (d.F h).card := by
  calc
    _ ≤ ∑ y, (d.FF h y).card := sum_le_sum fun _ _ ↦ by split_ifs <;> omega
    _ = _ := ff_slots d h
    _ ≤ ∑ _A ∈ d.F h, D := sum_le_sum fun A hA ↦ cap _ ((mem_F d).mp hA).1
    _ = _ := by simp [mul_comm]

lemma raw_clean (d : Data X Y) (h : Y) : rawRow d h ≤ 1000*pointMass d h + cleanRow d h := by
  unfold rawRow pointMass cleanRow; rw [mul_sum,← sum_add_distrib]
  apply sum_le_sum; intro y _
  by_cases ha : d.I.Adj h y <;> simp [ha]; split_ifs <;> omega

lemma clean_le_raw (d : Data X Y) (h : Y) : cleanRow d h ≤ rawRow d h := by
  apply sum_le_sum; intro y _
  by_cases ha : d.I.Adj h y <;> simp [ha]; split_ifs <;> omega

lemma hub_turn_count (d : Data X Y) (b : ℕ) : (hubLayer d b).S = ∑ h ∈ hubs d b, cleanRow d h := by
  rw [Data.S,sum_comm,← sum_ite_mem_eq (hubs d b)]; apply sum_congr rfl; intro h _
  by_cases hh : h ∈ hubs d b
  · simp only [hh,if_true,cleanRow]; apply sum_congr rfl; intro y _
    simp only [Data.turn,hubLayer,hh,true_and]
    change (if d.I.Adj h y ∧ 1000*(d.common h y).card ≤ (d.FF h y).card then d.FF h y else ∅).card = _
    split <;> rfl
  · simp [Data.turn,hubLayer,hh]

/-- Retained turns in one dyadic hub layer. The original `H` is ignored. -/
theorem retained_turns (d : Data X Y) {D N : ℕ} (hN : 0 < N)
    (cap : ∀ A ∈ d.W, (d.N A).card ≤ D) (slots : ∀ h, (d.F h).card ≤ N) :
    ∃ b, 0 < b ∧ b ≤ N ∧ ∑ h, rawRow d h ≤ 1000 * ∑ h, pointMass d h +
      100*D*(∑ h, (d.row h).card) + levels N * (hubLayer d b).S := by
  let w := fun h ↦ if rich d h then cleanRow d h else 0
  obtain ⟨b,hb,hbN,hs⟩ := select_band univ (fun h ↦ (d.F h).card) w hN (fun h _ ↦ slots h)
    (fun h _ hz ↦ by have hc := (clean_le_raw d h).trans (raw_cap d cap h); rw [hz,mul_zero] at hc; simp [w,Nat.eq_zero_of_le_zero hc])
  have hh : (∑ h ∈ univ.filter (fun h ↦ band b (d.F h).card), w h) = (hubLayer d b).S := by
    rw [hub_turn_count]; simp only [w,hubs,sum_filter,ite_and]; apply sum_congr rfl
    intro h _; split_ifs <;> rfl
  rw [hh] at hs
  refine ⟨b,hb,hbN,?_⟩
  calc
    _ ≤ ∑ h, (1000 * pointMass d h + 100*D*(d.row h).card + w h) := by
      apply sum_le_sum; intro h _; by_cases hr : rich d h
      · simpa [w,hr] using (raw_clean d h).trans (by omega : 1000*pointMass d h + cleanRow d h ≤
            1000*pointMass d h + 100*D*(d.row h).card + cleanRow d h)
      · have hc := raw_cap d cap h
        have hle : (d.F h).card ≤ 100*(d.row h).card := (lt_of_not_ge hr).le
        have hs' := Nat.mul_le_mul_left D hle
        simp only [w,if_neg hr,add_zero]; nlinarith only [hc,hs',Nat.zero_le (pointMass d h)]
    _ ≤ _ := by simp only [sum_add_distrib,← mul_sum]; omega

def mixedData (R : X → Y → Prop) (k K : ℕ) : Data X Y :=
  ⟨R,pool R K,univ,layer (tr R) k⟩

omit [Fintype Y] in
lemma common_eq (d : Data X Y) (h y : Y) : d.common h y = both (tr d.G) h y := by
  ext; simp [Data.common,Data.row,both,tr]

lemma raw_rectangles (R : X → Y → Prop) (k K : ℕ) :
    ∑ h, rawRow (mixedData R k K) h = ∑ A ∈ pool R K, rectangles R (pool (tr R) k) A := by
  let d := mixedData R k K
  unfold rectangles; rw [sum_card_filter_swap]
  have ff (P : Y × Y) : ((pool R K).filter fun A ↦ crosses R A P) = d.FF P.1 P.2 := by
    ext A; simp only [mem_filter,Data.FF,mem_inter,mem_F]
    unfold crosses; tauto
  simp only [ff]; rw [← sum_ite_mem_eq (pool (tr R) k), Fintype.sum_prod_type]
  apply sum_congr rfl; intro h _; apply sum_congr rfl; intro y _
  by_cases hh : (h,y) ∈ pool (tr R) k <;> simp [mixedData,layer,hh,d]

lemma layer_point_mass (R : X → Y → Prop) (k K : ℕ) :
    ∑ h, pointMass (mixedData R k K) h = mass (tr R) k := by
  unfold mass; rw [← sum_ite_mem_eq (pool (tr R) k),Fintype.sum_prod_type]
  simp only [pointMass,common_eq]; apply sum_congr rfl; intro h _; apply sum_congr rfl; intro y _
  by_cases hh : (h,y) ∈ pool (tr R) k <;> simp [mixedData,layer,hh,code]

lemma layer_bounds (R : X → Y → Prop) {k K b : ℕ} (hK : 29 ≤ K) (hb : 0 < b) :
    Bounds (hubLayer (mixedData R k K) b) K (2*k) b := by
  let d := mixedData R k K
  refine ⟨hK,hb,fun A hA ↦ (mem_pool.mp hA).1,fun A hA ↦ ?_,fun h hh ↦ ?_,fun h hh ↦ ?_,fun h y hh ↦ ?_⟩
  · exact ⟨(mem_pool.mp hA).2.1,(mem_pool.mp hA).2.2.le⟩
  · have hband := (mem_filter.mp hh).2.2; exact ⟨hband.1,hband.2.le⟩
  · exact (mem_filter.mp hh).2.1
  · change (d.common h y).card ≤ _; rw [common_eq]; exact (mem_pool.mp hh).2.2.le

end
end E713.MildProof
