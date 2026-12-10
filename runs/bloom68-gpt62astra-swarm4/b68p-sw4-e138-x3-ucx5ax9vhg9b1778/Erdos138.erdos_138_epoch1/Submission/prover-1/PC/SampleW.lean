import Submission.PC.SampleCap

/-! The last sparse correction on exact cell addresses. Large dictionary members must see
both output shades after the correction. Counting on their distinct cells costs only
the number of members of the restricted dictionary. The simultaneous sparse cap is
tested on the separate dictionary of physical rows. -/
namespace PC
open Finset

private lemma avoidSymbol_pow {b n t : ℕ} (hb : 2 ≤ b) (h : b*t ≤ n) :
    2^t * (b-1)^n ≤ b^n := by
  let z : ℕ := b-1
  have hz : z+1=b := by dsimp [z]; omega
  have hh := pow_add_mul_le_add_pow (a := z) (b := 1) (by omega : 0 ≤ z) (by omega) (z+1)
  have hbase : 2*z^b ≤ b^b := by
    rw [←hz]
    simp only [Nat.cast_id, mul_one, Nat.add_sub_cancel] at hh
    have ht : z * z^z ≤ (z+1)*z^z := Nat.mul_le_mul_right _ (Nat.le_succ _)
    rw [pow_succ'] at hh ⊢
    omega
  have hrem : z^(n-b*t) ≤ b^(n-b*t) := Nat.pow_le_pow_left (by omega) _
  have he : b*t+(n-b*t)=n := Nat.add_sub_of_le h
  change 2^t * z^n ≤ b^n
  calc
    _ = (2*z^b)^t * z^(n-b*t) := by rw [mul_pow,← pow_mul,Nat.mul_assoc,← pow_add,he]
    _ ≤ (b^b)^t * b^(n-b*t) := Nat.mul_le_mul (Nat.pow_le_pow_left hbase _) hrem
    _ = _ := by rw [←pow_mul, ←pow_add,he]

private lemma avoidSymbol_card {A : Type*} [Fintype A] [DecidableEq A] {b t : ℕ}
    (hb : 2 ≤ b) (S : Finset A) (z : A → Fin b) (ht : b*t ≤ S.card) :
    2^t * (univ.filter fun W : A → Fin b => ∀ a ∈ S, W a ≠ z a).card ≤
    Fintype.card (A → Fin b) := by
  classical
  let F (a : A) : Finset (Fin b) := if a ∈ S then univ.erase (z a) else univ
  have he : (univ.filter fun W : A → Fin b => ∀ a ∈ S, W a ≠ z a) = Fintype.piFinset F := by
    ext W
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro hh a
      by_cases h : a ∈ S
      · simpa [F,h] using hh a h
      · simp [F,h]
    · intro hh a h
      simpa [F,h] using hh a
  have hf (a : A) : (F a).card = if a ∈ S then b-1 else b := by
    by_cases h : a ∈ S <;> simp [F,h,card_erase_of_mem]
  let n := Fintype.card A
  have htot : S.card+(n-S.card)=n := Nat.add_sub_of_le S.card_le_univ
  rw [he,Fintype.card_piFinset]
  simp only [hf,prod_ite,filter_mem_eq_inter,univ_inter, ← sdiff_eq_filter,prod_const,
    card_sdiff_of_subset (subset_univ S),card_univ,Fintype.card_fun,Fintype.card_fin]
  change 2^t * ((b-1)^S.card * b^(n-S.card)) ≤ b^n
  calc _ = (2^t*(b-1)^S.card)*b^(n-S.card) := (Nat.mul_assoc ..).symm
       _ ≤ b^S.card*b^(n-S.card) := Nat.mul_le_mul_right _ (avoidSymbol_pow hb ht)
       _ = _ := by rw [← pow_add, htot]

/-- One sparse exact-address table works for the physical upper cap and all large repair tests
simultaneously. -/
theorem sampleW {E A : Type*} [Fintype E] [Fintype A] [DecidableEq A] {k b s : ℕ}
    (T : Finset (Finset A)) (base : A → Bool) (sites : E → Finset (Fin k)) (key : E → Fin k → A)
    (hb : 2 ≤ b) (hmul : ∀ e a, ((sites e).filter fun j => key e j = a).card ≤ 2)
    (hcap : Fintype.card E * 2^(k+1) < b^(s/2)) (hbudget : 4*T.card < 2^(k/(6*b))) :
    ∃ W : A → Fin b, (∀ e, ((sites e).filter fun j => (W (key e j)).val = 0).card < s) ∧
      ∀ S ∈ T, k ≤ 6*S.card → ∀ shade : Bool, ∃ a ∈ S, (base a ^^ decide ((W a).val = 0)) = shade := by
  classical
  let t := k/(6*b)
  let Ω := A → Fin b
  let total := Fintype.card Ω
  let Cap := univ.filter fun W : Ω => ∃ e, s ≤ ((sites e).filter fun j => (W (key e j)).val = 0).card
  have h1 : 2*Cap.card < total := sampleCap_flat_half sites key hb hmul hcap
  let I := ↥T × Bool
  let z (shade : Bool) (a : A) : Fin b := if base a = shade then ⟨1,by omega⟩ else ⟨0,by omega⟩
  have hbit (shade : Bool) (a : A) : (base a ^^ decide ((z shade a).val = 0)) = shade := by
    cases h : base a <;> cases shade <;> simp [z,h]
  let box (i : I) : Finset Ω := if k ≤ 6*i.1.val.card then
    univ.filter fun W => ∀ a ∈ i.1.val, W a ≠ z i.2 a else ∅
  have hbox (i : I) : 2^t * (box i).card ≤ total := by
    by_cases h : k ≤ 6*i.1.val.card
    · rw [show box i = _ from if_pos h]
      apply avoidSymbol_card hb
      have hq := Nat.div_mul_le_self k (6*b)
      change t*(6*b) ≤ k at hq
      rw [show t*(6*b) = 6*(b*t) by ring] at hq
      omega
    · simp [box,h]
  let Bad := univ.biUnion box
  have hbad : 2^t * Bad.card ≤ (2*T.card)*total := calc
    _ ≤ 2^t * ∑ i, (box i).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ i, 2^t*(box i).card := mul_sum ..
    _ ≤ ∑ _i : I, total := sum_le_sum fun i _ => hbox i
    _ = _ := by simp [I, Nat.mul_comm]
  have hpos : 0 < total := by change 0 < Fintype.card (A → Fin b); simp; positivity
  have h2 : 2*Bad.card < total := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2^t) ?_
    calc 2^t*(2*Bad.card) = 2*(2^t*Bad.card) := by ac_rfl
         _ ≤ 2*((2*T.card)*total) := Nat.mul_le_mul_left _ hbad
         _ = (4*T.card)*total := by ring
         _ < _ := Nat.mul_lt_mul_of_pos_right hbudget hpos
  have hlt : (Cap ∪ Bad).card < (univ : Finset Ω).card := (card_union_le Cap Bad).trans_lt (by
    change Cap.card+Bad.card < total; omega)
  obtain ⟨W,_,hW⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨W,fun e => lt_of_not_ge fun h => hW (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e,h⟩)),?_⟩
  intro S hS hsize shade
  let i : I := (⟨S,hS⟩,shade)
  have hh : W ∉ box i := fun h => hW (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩))
  have hex : ∃ a ∈ S, W a = z shade a := by
    by_contra! none
    exact hh (by simpa [box,i,hsize] using none)
  obtain ⟨a,ha,ha'⟩ := hex
  exact ⟨a,ha,by rw [ha']; exact hbit shade a⟩

end PC
