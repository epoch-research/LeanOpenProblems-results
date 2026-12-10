import FormalConjecturesUtil

/-! A sign kernel obtained by identifying a residue class with its negative. -/

namespace Erdos126

lemma sum_keydiff_nonneg {α β : Type*} [DecidableEq β]
    (B : Finset α) (u v : α → β) (J : β → β)
    (hu : ∀ a, J (u a) = v a) (hv : ∀ a, J (v a) = u a) :
    0 ≤ ∑ a ∈ B, ∑ b ∈ B, ((if u a = u b then (1:ℝ) else 0) - (if u a = v b then 1 else 0)) := by
  classical
  let E := B.image u ∪ B.image v
  let I (x z : β) : ℝ := if x = z then 1 else 0
  let F (a : α) (z : β) : ℝ := I (u a) z - I (v a) z
  let K (a b : α) : ℝ := I (u a) (u b) - I (u a) (v b)
  have hE1 {a} (h : a ∈ B) : u a ∈ E := Finset.mem_union_left _ (Finset.mem_image_of_mem _ h)
  have hE2 {a} (h : a ∈ B) : v a ∈ E := Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
  have hI (x y) (hx : x ∈ E) : (∑ z ∈ E, I x z * I y z) = I x y := by
    simp [I, eq_comm]
    grind
  have hFF {a} (ha : a ∈ B) (b) : (∑ z ∈ E, F a z * F b z) = 2 * K a b := by
    have hvs : v a = v b ↔ u a = u b := by
      constructor
      · intro h; simpa only [hv] using congrArg J h
      · intro h; simpa only [hu] using congrArg J h
    have hns : v a = u b ↔ u a = v b := by
      constructor
      · intro h; simpa only [hu, hv] using congrArg J h
      · intro h; simpa only [hu, hv] using congrArg J h
    simp only [F, sub_mul, mul_sub, Finset.sum_sub_distrib, hI _ _ (hE1 ha), hI _ _ (hE2 ha)]
    simp only [I, K, hvs, hns]
    ring
  have he : (∑ a ∈ B, ∑ b ∈ B, 2*K a b) = ∑ z ∈ E, (∑ a ∈ B, F a z)^2 := by
    calc _ = ∑ a ∈ B, ∑ b ∈ B, ∑ z ∈ E, F a z * F b z := by
           exact Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b _ => (hFF ha b).symm))
         _ = ∑ a ∈ B, ∑ z ∈ E, ∑ b ∈ B, F a z * F b z := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
         _ = ∑ z ∈ E, ∑ a ∈ B, ∑ b ∈ B, F a z * F b z := Finset.sum_comm
         _ = _ := by simp only [sq, Finset.sum_mul, Finset.mul_sum]; apply Finset.sum_congr rfl; intro z hz; apply Finset.sum_congr rfl; intro a ha; apply Finset.sum_congr rfl; intro b hb; ring
  have hsum := he.symm ▸ (Finset.sum_nonneg (s:=E) (fun z _ => sq_nonneg (∑ a ∈ B, F a z)))
  simp only [← Finset.mul_sum] at hsum
  change 0 ≤ ∑ a ∈ B, ∑ b ∈ B, K a b
  linarith

end Erdos126
