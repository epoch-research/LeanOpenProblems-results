import Submission.E713.MixedLinkCharge

/-! # Summation of the point charges over ordered hubs and sites -/
namespace E713.MixedLink
open Finset
open scoped Classical BigOperators
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y] {d : Data X Y} {K L b : ℕ}

private lemma sum_cap {α : Type*} {s : Finset α} {f : α → ℕ} {m c : ℕ}
    (hs : s.card ≤ m) (hf : ∀ i ∈ s, f i ≤ c) : ∑ i ∈ s, f i ≤ m*c :=
  (sum_le_card_nsmul _ _ _ hf).trans (Nat.mul_le_mul_right _ hs)

private lemma sum_by_spoke (f : Site X Y → ℕ) :
    ∑ p, f p = ∑ h, ∑ A, ∑ U, ∑ V, f ⟨A,V,h,U⟩ := by
  let e : (Y × Pair X × Pair X × Pair X) ≃ Site X Y :=
    ⟨fun ⟨h,A,U,V⟩ ↦ ⟨A,V,h,U⟩,fun p ↦ (p.h,p.a,p.u,p.v),fun _ ↦ rfl,fun _ ↦ rfl⟩
  simpa only [Fintype.sum_prod_type,e,Equiv.coe_fn_mk] using (e.sum_comp f).symm

private lemma weight_by_spoke (d : Data X Y) (w : Pair X → Pair X → ℕ) :
    ∑ p, d.siteWeight w p = ∑ h ∈ d.H, ∑ A ∈ d.F h, ∑ _U ∈ d.F h, ∑ V ∈ d.W, w A V := by
  rw [sum_by_spoke]
  simp only [Data.siteWeight,ite_and,sum_ite_irrel,sum_const_zero,sum_ite_mem_eq]

private lemma weight_by_pair (d : Data X Y) (w : Pair X → Pair X → ℕ) :
    ∑ p, d.siteWeight w p = ∑ A ∈ d.W, ∑ V ∈ d.W, ∑ h ∈ d.H ∩ d.N A, ∑ _U ∈ d.F h, w A V := by
  have eq (p : Site X Y) : d.siteWeight w p =
      if p.a ∈ d.W ∧ p.v ∈ d.W ∧ p.h ∈ d.H ∩ d.N p.a ∧ p.u ∈ d.F p.h then w p.a p.v else 0 := by
    unfold Data.siteWeight
    congr 1; apply propext; rw [mem_F d (A := p.a),mem_inter]; tauto
  rw [sum_site]; simp only [eq,ite_and,sum_ite_irrel,sum_const_zero,sum_ite_mem_eq]

theorem R_cap (bd : Bounds d K L b) (A : Pair X) {V : Pair X} (hv : V ∈ d.W) : d.R A V ≤ 2*K :=
  Finset.sup_le fun _ _ ↦ (card_le_card (filter_subset ..)).trans (bd.layer _ hv).2

/-- Crude site estimate: useful for (1), without averaging `R` over the roots. -/
theorem upper_coarse (hf : d.Free) (bd : Bounds d K L b) :
    d.E ≤ 1856 * K * d.W.card * d.H.card * b^2 * L^2 := by
  have hw {A V : Pair X} (ha : A ∈ d.W) (hv : V ∈ d.W) : d.pointWeight L A V ≤ 4*K*L^2 := by
    apply Nat.mul_le_mul_right
    have := R_cap bd A hv; have := R_cap bd V ha; omega
  have budget : (∑ p, d.siteWeight (d.pointWeight L) p) ≤
      d.H.card * ((2*b)*((2*b)*(d.W.card*(4*K*L^2)))) := by
    rw [weight_by_spoke]
    apply sum_cap le_rfl; intro h hh
    apply sum_cap (bd.pointLayer _ hh).2; intro A ha
    apply sum_cap (bd.pointLayer _ hh).2; intro U _
    exact sum_cap le_rfl fun V hv ↦ hw ((mem_F _).mp ha).1 hv
  exact (E_point_budget hf bd).trans ((Nat.mul_le_mul_left _ budget).trans_eq (by ring))

/-- The refined upper half of (2), valid for arbitrary subfamilies `W`. -/
theorem upper_bound (hf : d.Free) (bd : Bounds d K L b) :
    d.E ≤ 928 * L^2 * K * b * ∑ A ∈ d.W, ∑ V ∈ d.W, d.R A V := by
  have hm (A V : Pair X) (ha : A ∈ d.W) :
      (∑ h ∈ d.H ∩ d.N A, ∑ _U ∈ d.F h, d.pointWeight L A V) ≤
        (4*K*b)*d.pointWeight L A V := by
    have hN : (d.H ∩ d.N A).card ≤ 2*K :=
      (card_le_card inter_subset_right).trans (bd.layer _ ha).2
    calc
      _ ≤ (2*K)*((2*b)*d.pointWeight L A V) := sum_cap hN fun h hh ↦
        sum_cap (bd.pointLayer _ (mem_inter.mp hh).1).2 fun _ _ ↦ le_rfl
      _ = _ := by ring
  have budget := sum_le_sum (s := d.W) fun A ha ↦ sum_le_sum (s := d.W) fun V _ ↦ hm A V ha
  rw [← weight_by_pair] at budget
  simp only [← mul_sum,Data.pointWeight,← sum_mul,sum_add_distrib] at budget
  have swap : (∑ A ∈ d.W, ∑ V ∈ d.W, d.R V A) = ∑ A ∈ d.W, ∑ V ∈ d.W, d.R A V := sum_comm
  rw [swap] at budget
  exact (E_point_budget hf bd).trans ((Nat.mul_le_mul_left _ budget).trans_eq (by ring))

end
end E713.MixedLink
