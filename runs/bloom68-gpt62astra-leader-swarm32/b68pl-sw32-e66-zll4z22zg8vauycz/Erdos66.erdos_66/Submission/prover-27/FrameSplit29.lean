import Submission.NearFrame23

/-! Splitting a middle window into its low word and last digit. -/
namespace Erdos66.NearFrame
open Finset
noncomputable section

private theorem eq_digits_of_split29 {C c v a b d f : ℕ} (hC : 0<C) (hc : c<C)
    (h : v + C*(a+b) = c+C*(d+f)) : v%C=c ∧ a+b+v/C=d+f := by
  constructor
  · have := congrArg (·%C) h
    simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc] using this
  · have := congrArg (·/C) h
    simpa only [Nat.add_mul_div_left _ _ hC,Nat.div_eq_of_lt hc,zero_add,Nat.add_comm (v/C)] using this

private def part29 {L B : ℕ} (hL : 0<L) (z : Fin (L*B)) : Fin L × Fin B :=
  (⟨z.val%L,Nat.mod_lt _ hL⟩, ⟨z.val/L,(Nat.div_lt_iff_lt_mul hL).mpr (Nat.mul_comm L B ▸ z.isLt)⟩)

private def pack29 {L B : ℕ} (u : Fin L) (v : Fin B) : Fin (L*B) :=
  ⟨u.val+L*v.val,calc
     _ < L*(v.val+1) := by rw [Nat.mul_add_one]; have := u.isLt; omega
     _ ≤ _ := Nat.mul_le_mul_left _ v.isLt⟩

@[simp] private theorem pack_part29 {L B : ℕ} (hL : 0<L) (z : Fin (L*B)) :
    pack29 (part29 hL z).1 (part29 hL z).2=z := Fin.ext (Nat.mod_add_div _ _)

@[simp] private theorem part_pack29 {L B : ℕ} (hL : 0<L) (u : Fin L) (v : Fin B) :
    part29 hL (pack29 u v)=(u,v) := by
  ext <;> simp [part29,pack29,Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt u.isLt,Nat.mod_eq_of_lt u.isLt]

@[simp] private theorem mem_middlePairs29 {C z d e : ℕ} {P : ℕ → ℕ → Prop} {x : Fin C × Fin C} :
    x ∈ middlePairs C z d e P ↔ x.1.val + x.2.val + d = z+C*e ∧ P x.1.val x.2.val := by
  classical simp [middlePairs]

/-- The middle count for two concatenated words, as the product-sum of the middle counts
for the separately prescribed low and high words of each endpoint. -/
theorem middlePairs_split {L B z cin cout : ℕ} (hL : 0<L) (hc : cin<2)
    (P lo hi : ℕ → ℕ → Prop)
    (hP : ∀ x y : Fin (L*B), P x y ↔ lo (x.val%L) (y.val%L) ∧ hi (x.val/L) (y.val/L)) :
    (middlePairs (L*B) z cin cout P).card = ∑ d : Fin 2,
      (middlePairs L (z%L) cin d lo).card * (middlePairs B (z/L) d cout hi).card := by
  classical
  let In := Fin (L*B) × Fin (L*B)
  let carry (a : In) : Fin 2 := ⟨(a.1.val%L + a.2.val%L + cin)/L, by
    apply (Nat.div_lt_iff_lt_mul hL).mpr
    have := Nat.mod_lt a.1.val hL; have := Nat.mod_lt a.2.val hL; omega⟩
  let decomp (a : In) := (((part29 hL a.1).1, (part29 hL a.2).1),((part29 hL a.1).2, (part29 hL a.2).2))
  let merge (a : (Fin L × Fin L) × (Fin B × Fin B)) := (pack29 a.1.1 a.2.1,pack29 a.1.2 a.2.2)
  have hset (a : In) (d : Fin 2) : a ∈ (middlePairs (L*B) z cin cout P).filter (carry · = d) ↔
      decomp a ∈ middlePairs L (z%L) cin d lo ×ˢ middlePairs B (z/L) d cout hi := by
    dsimp only [In] at a
    simp only [mem_filter, mem_middlePairs29, mem_product, decomp, part29]
    rw [@mem_middlePairs29 (L*B) z cin cout P a, hP a.1 a.2]
    let v := a.1.val%L + a.2.val%L + cin
    have h₁ : a.1.val+a.2.val+cin = v + L*(a.1.val/L+a.2.val/L) := by
      dsimp [v]; nlinarith [Nat.mod_add_div a.1.val L,Nat.mod_add_div a.2.val L]
    have h₂ : z+L*B*cout = z%L + L*(z/L+B*cout) := by nlinarith [Nat.mod_add_div z L]
    change ((_ ∧ lo _ _ ∧ hi _ _) ∧ carry a = d) ↔ (_ ∧ lo _ _) ∧ _ ∧ hi _ _
    rw [h₁,h₂]
    constructor
    · rintro ⟨⟨h,hl,hh⟩,rfl⟩
      obtain ⟨hm,hd⟩ := eq_digits_of_split29 hL (Nat.mod_lt _ hL) h
      exact ⟨⟨show v=z%L+L*(v/L) by rw [←hm,Nat.mod_add_div], hl⟩, hd, hh⟩
    · rintro ⟨⟨he,hl⟩,hu,hh⟩
      change v = z%L + L*d at he
      have hm : v/L=d := by rw [he,Nat.add_mul_div_left _ _ hL,Nat.div_eq_of_lt (Nat.mod_lt _ hL),zero_add]
      refine ⟨⟨?_,hl,hh⟩,Fin.ext hm⟩
      rw [he]; nlinarith only [congrArg (L * ·) hu]
  calc
    _ = ∑ d : Fin 2, ((middlePairs (L*B) z cin cout P).filter (carry · = d)).card :=
      card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
    _ = _ := by
      apply sum_congr rfl; intro d _
      rw [← card_product]
      exact card_bij' (fun a _ => decomp a) (fun a _ => merge a)
        (fun a ha => (hset a d).mp ha) (fun a ha => (hset (merge a) d).mpr <| by simpa [merge,decomp] using ha)
        (fun a _ => by simp [merge,decomp]) (fun a _ => by simp [merge,decomp])

end
end Erdos66.NearFrame
