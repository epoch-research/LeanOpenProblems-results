import Submission.ShadowMomentCharge

/-! The squared list mass is measured on ordered pairs. Rerooting by two
places preserves the six-label records and stays in a two-step-closed pole
set. At least one of the three positions is a largest antipode. -/

namespace Shadow713.Moment
open Finset SimpleGraph
noncomputable section
open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {V : Type*} [Fintype V] {G : SimpleGraph V}

def MaxHex (G : SimpleGraph V) (a b c : Pair V) := Hex G a b c ∧
  cap G b.1 b.2 ≤ cap G a.1 a.2 ∧ cap G c.1 c.2 ≤ cap G a.1 a.2

def massAt (R : Pair V → Pair V → Pair V → Prop) (a : Pair V) := ∑ b, ∑ c, bit (R a b c)

private theorem massAt_eq (a : Pair V) (R : Pair V → Pair V → Pair V → Prop)
    (hR : ∀ b c, R a b c → Hex G a b c) : massAt R a = cap G a.1 a.2 ^2 *
      prob (fun ef : Entry G a.1 a.2 × Entry G a.1 a.2 ↦ R a (ef.1.val.2,ef.2.val.1) (ef.2.val.2,ef.1.val.1)) := by
  let T := univ.filter (fun bc : Pair V × Pair V ↦ R a bc.1 bc.2)
  let S := univ.filter (fun ef : Entry G a.1 a.2 × Entry G a.1 a.2 ↦ R a (ef.1.val.2,ef.2.val.1) (ef.2.val.2,ef.1.val.1))
  have he : S.card = T.card := by
    apply card_bij (fun ef _ ↦ ((ef.1.val.2,ef.2.val.1),(ef.2.val.2,ef.1.val.1)))
    · intro _ h; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩
    · rintro ⟨⟨⟨r,w⟩,he⟩,⟨⟨s,v⟩,hf⟩⟩ _ ⟨⟨⟨r',w'⟩,he'⟩,⟨⟨s',v'⟩,hf'⟩⟩ _ h; simpa [Prod.mk.injEq,and_assoc,and_comm,and_left_comm] using h
    · rintro ⟨b,c⟩ h; have hh := hR b c (mem_filter.mp h).2
      let e : Entry G a.1 a.2 := ⟨(c.2,b.1),mem_filter.mpr ⟨mem_univ _,hex_entry hh⟩⟩
      let f : Entry G a.1 a.2 := ⟨(b.2,c.1),mem_filter.mpr ⟨mem_univ _,hex_entry (hex_swap hh)⟩⟩
      exact ⟨(e,f),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩
  have ht : massAt R a = T.card := by unfold massAt; rw [← Fintype.sum_prod_type (fun bc : Pair V × Pair V ↦ bit (R a bc.1 bc.2))]; simp only [bit,sum_boole,T]
  rw [ht,← he,prob_eq]; simp only [Fintype.card_prod,← sq,Nat.cast_pow,card_entry]
  change (S.card : ℝ) = cap G a.1 a.2 ^2 * (S.card / cap G a.1 a.2 ^2)
  by_cases h : cap G a.1 a.2 = 0
  · have hS : S.card = 0 := by
      have := S.card_le_univ; simp only [Fintype.card_prod] at this
      have h0 : Fintype.card (Entry G a.1 a.2) = 0 := by exact_mod_cast (card_entry (G := G) a.1 a.2).trans h
      simpa [h0] using this
    simp [h,hS]
  · field_simp

theorem clear_mass (a : Pair V) : massAt (Hex G) a = cap G a.1 a.2 ^2 * edgeProb (fun e f : Entry G a.1 a.2 ↦ Clear G a.1 a.2 e.val f.val) :=
  massAt_eq a _ (fun _ _ h ↦ h)

theorem compat_mass (a : Pair V) : massAt (MaxHex G) a = cap G a.1 a.2 ^2 * edgeProb (Rel G a.1 a.2) :=
  massAt_eq a _ (fun _ _ h ↦ h.1)

def Closed (G : SimpleGraph V) (S : Finset V) : Prop := ∀ ⦃x y z⦄, x ∈ S → G.Adj x y → G.Adj y z → z ∈ S

private theorem rotate_sum {X : Type*} [Fintype X] (f : X → X → X → ℝ) :
    ∑ x, ∑ y, ∑ z, f y z x = ∑ x, ∑ y, ∑ z, f x y z := by
  rw [sum_comm]; apply sum_congr rfl; intro _ _; rw [sum_comm]

private theorem mask_mass (S : Finset V) (R : Pair V → Pair V → Pair V → Prop) :
    ∑ a, ∑ b, ∑ c, bit (a.1 ∈ S ∧ R a b c) = ∑ p ∈ S, ∑ z, massAt R (p,z) := by
  rw [Fintype.sum_prod_type]; change (∑ p, ∑ z, ∑ b, ∑ c, bit (p ∈ S ∧ R (p,z) b c)) = _
  rw [← univ_inter S,← sum_ite_mem]; simp only [univ_inter]
  apply sum_congr rfl; intro p _; by_cases h : p ∈ S <;> simp [bit,h,massAt]

/-- Rotation is valid also for just one of the two orientations. -/
theorem rotation (S : Finset V) (hS : Closed G S) :
    ∑ p ∈ S, ∑ z, massAt (Hex G) (p,z) ≤ 3 * ∑ p ∈ S, ∑ z, massAt (MaxHex G) (p,z) := by
  let f (a b c : Pair V) := bit (a.1 ∈ S ∧ MaxHex G a b c)
  have per (a b c : Pair V) : bit (a.1 ∈ S ∧ Hex G a b c) ≤ f a b c + f b c a + f c a b := by
    by_cases h : a.1 ∈ S ∧ Hex G a b c
    · obtain ⟨ha,hh⟩ := h
      have ab := hh.2.2.2.1; have bc := hh.2.2.2.2.1; have ca := hh.2.2.2.2.2
      have hb := hS ha ca.2.2.2 bc.2.2.1.symm
      have hc := hS ha ab.2.2.1 bc.2.2.2.symm
      have ok : (a.1 ∈ S ∧ MaxHex G a b c) ∨ (b.1 ∈ S ∧ MaxHex G b c a) ∨ (c.1 ∈ S ∧ MaxHex G c a b) := by
        rcases le_total (cap G a.1 a.2) (cap G b.1 b.2) with h|h
        · rcases le_total (cap G b.1 b.2) (cap G c.1 c.2) with k|k
          · exact Or.inr (Or.inr ⟨hc,hex_rot (hex_rot hh),h.trans k,k⟩)
          · exact Or.inr (Or.inl ⟨hb,hex_rot hh,k,h⟩)
        · rcases le_total (cap G c.1 c.2) (cap G a.1 a.2) with k|k
          · exact Or.inl ⟨ha,hh,h,k⟩
          · exact Or.inr (Or.inr ⟨hc,hex_rot (hex_rot hh),k,h.trans k⟩)
      rcases ok with h|h|h <;> simp only [bit,f,ha,hh,true_and,if_true,h] <;> split_ifs <;> norm_num
    · simp only [bit,if_neg h]; exact add_nonneg (add_nonneg (bit_nonneg _) (bit_nonneg _)) (bit_nonneg _)
  rw [← mask_mass,← mask_mass]
  refine (sum_le_sum fun a _ ↦ sum_le_sum fun b _ ↦ sum_le_sum fun c _ ↦ per a b c).trans_eq ?_
  have rot2 := (rotate_sum (fun x y z ↦ f y z x)).trans (rotate_sum f)
  simp only [sum_add_distrib]; rw [rotate_sum f,rot2]; dsimp [f]; ring

end
end Shadow713.Moment
