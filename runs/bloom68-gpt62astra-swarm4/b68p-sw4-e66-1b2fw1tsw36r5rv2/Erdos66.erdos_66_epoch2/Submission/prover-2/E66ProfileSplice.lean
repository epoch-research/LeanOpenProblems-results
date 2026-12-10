import Submission.E66CarryProduct

/-! Splice new paired digits into disjoint physical slots. Unpainted bits are
copied one by one, including bits in both grids at an unequal-period seam. -/
set_option autoImplicit false
noncomputable section
namespace E66ProfilePhysical
open E66Layout E66CarryProduct Finset
open scoped Classical

def rawBits (T : ℕ) (U : Finset Slot) := (range T).filter fun j => ∀ u ∈ U, ¬u.contains j
def one (j : ℕ) : Slot := ⟨j,1⟩
def tiles (T : ℕ) (U : Finset Slot) := U ∪ (rawBits T U).image one

theorem one_contains (i j : ℕ) : (one i).contains j ↔ i=j := by
  simp only [one,Slot.contains,Slot.stop]; omega

theorem tiling_tiles {S U : Finset Slot} {H T : ℕ} (h : Layout.IsTiling S 0 H)
    (hU : U ⊆ S) (hT : H ≤ T) : Layout.IsTiling (tiles T U) 0 T := by
  constructor
  · intro u hu
    rcases mem_union.mp hu with hu|hu
    · obtain ⟨a,b,c⟩ := h.1 u (hU hu); exact ⟨a,b,c.trans hT⟩
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hu
      have hj' := mem_range.mp (mem_filter.mp hj).1
      exact ⟨by exact Nat.zero_lt_one, Nat.zero_le _, hj'⟩
  · intro j _ hj
    by_cases hhit : ∃ u ∈ U, u.contains j
    · obtain ⟨u,hu,huj⟩ := hhit
      refine ⟨u,⟨mem_union_left _ hu,huj⟩,?_⟩
      rintro v ⟨hv,hvj⟩; rcases mem_union.mp hv with hv|hv
      · exact (h.2 j (Nat.zero_le _) (huj.2.trans_le (h.1 u (hU hu)).2.2)).unique ⟨hU hv,hvj⟩ ⟨hU hu,huj⟩
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
        obtain rfl := (one_contains i j).mp hvj
        exact False.elim ((mem_filter.mp hi).2 u hu huj)
    · push Not at hhit
      refine ⟨one j, ⟨mem_union_right _ (mem_image_of_mem one (mem_filter.mpr ⟨mem_range.mpr hj,hhit⟩)), (one_contains ..).mpr rfl⟩, ?_⟩
      rintro v ⟨hv,hvj⟩; rcases mem_union.mp hv with hv|hv
      · exact False.elim (hhit v hv hvj)
      · obtain ⟨i,_,rfl⟩ := mem_image.mp hv
        rw [(one_contains i j).mp hvj]

/-- Equality off the interiors of the specified reads; it does not assert
that the physical words or the keys are injective. -/
def Off (U : Finset Slot) (a c : ℕ) := ∀ j, (∀ u ∈ U, ¬ u.contains j) → a.testBit j = c.testBit j

theorem value_bits (u : Slot) (a j : ℕ) : (u.value a).testBit j = (decide (j<u.bits) && a.testBit (j+u.start)) := by
  simp [Slot.value,Slot.radix,Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]

theorem Off.value {U : Finset Slot} {a c : ℕ} (h : Off U a c) (v : Slot)
    (hv : ∀ j, v.contains j → ∀ u ∈ U, ¬u.contains j) : v.value a = v.value c := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [value_bits,value_bits]; by_cases hj : j<v.bits
  · rw [h _ (hv _ ⟨by omega,by unfold Slot.stop; omega⟩)]
  · simp [hj]

theorem Off.div {U : Finset Slot} {a c i : ℕ} (h : Off U a c) (hu : ∀ u ∈ U, u.stop ≤ i) :
    a/2^i=c/2^i := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_div_two_pow,Nat.testBit_div_two_pow]
  exact h _ (fun u hU hhit => by have := hu u hU; have := hhit.2; omega)

theorem Off.mod {U : Finset Slot} {a c i : ℕ} (h : Off U a c) (hu : ∀ u ∈ U, i ≤ u.start) :
    a%2^i=c%2^i := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow]; by_cases hj : j < i
  · rw [h _ (fun u hU hhit => by have := hu u hU; have := hhit.1; omega)]
  · simp [hj]

theorem off_of_raw {T a c : ℕ} {U : Finset Slot} (hi : a/2^T=c/2^T)
    (hr : ∀ j ∈ rawBits T U, (one j).value a = (one j).value c) : Off U a c := by
  intro j hj
  by_cases h : j<T
  · have he := congrArg (fun v : ℕ => v.testBit 0) (hr j (mem_filter.mpr ⟨mem_range.mpr h,hj⟩))
    simp only [value_bits,one,Nat.zero_lt_succ,decide_true,Bool.true_and,Nat.zero_add] at he
    exact he
  · obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    simpa [Nat.testBit_div_two_pow,hw,Nat.add_comm] using congrArg (fun v : ℕ => v.testBit w) hi

theorem tile_boundary {T j : ℕ} {U : Finset Slot} (h : Layout.IsTiling (tiles T U) 0 T)
    (hj : j≤T) (hcut : ∀ u ∈ U, ¬(u.start<j ∧ j<u.stop)) : j∈boundaries (tiles T U) T := by
  rcases eq_or_lt_of_le hj with rfl|hj
  · simp [boundaries]
  obtain ⟨u,⟨hu,h₁,h₂⟩,_⟩ := h.2 j (Nat.zero_le _) hj
  have he : u.start=j := by
    rcases mem_union.mp hu with hU|hU
    · exact le_antisymm h₁ (le_of_not_gt (fun hh => hcut u hU ⟨hh,h₂⟩))
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hU
      exact (one_contains i j).mp ⟨h₁,h₂⟩
  exact he ▸ (startAt T ⟨u,hu⟩).property

theorem in_tiling_cut {U S : Finset Slot} {H : ℕ} (h : Layout.IsTiling S 0 H) (hu : U ⊆ S)
    {v : Slot} (hv : v∈S) : ∀ u ∈ U, ¬(u.start<v.start ∧ v.start<u.stop) ∧ ¬(u.start<v.stop ∧ v.stop<u.stop) := by
  intro u hU
  obtain ⟨hp,_,hH⟩ := h.1 v hv
  have eqAt (j : ℕ) (hvj : v.contains j) (huj : u.contains j) : u=v :=
    (h.2 j (Nat.zero_le _) (hvj.2.trans_le hH)).unique ⟨hu hU,huj⟩ ⟨hv,hvj⟩
  constructor
  · rintro ⟨h₁,h₂⟩
    obtain rfl := eqAt v.start ⟨le_rfl,by unfold Slot.stop; omega⟩ ⟨h₁.le,h₂⟩
    omega
  · rintro ⟨h₁,h₂⟩
    obtain rfl := eqAt (v.stop-1) ⟨by unfold Slot.stop; omega, by unfold Slot.stop; omega⟩ ⟨by omega,by omega⟩
    omega

theorem balanced_sum {a b n : ℕ} (h : a+b=n) (j : ℕ) : E66CarryProduct.Balanced a b n j (trueBit a b j).val := by
  unfold E66CarryProduct.Balanced trueBit
  rw [←h,Nat.add_mod a b, Nat.mod_add_div]

theorem slot_sum {a b n : ℕ} (h : a+b=n) (v : Slot) :
    v.value a+v.value b+(trueBit a b v.start).val = v.value n+v.radix*(trueBit a b v.stop).val :=
  (balance_step v (balanced_sum h v.start)).mp (balanced_sum h v.stop)

theorem splice {T a b n m : ℕ} {U : Finset Slot} (ht : Layout.IsTiling (tiles T U) 0 T)
    (hab : a+b=n) (hi : n/2^T=m/2^T) (v w : (tiles T U) → ℕ)
    (fits : ∀ s, v s < s.val.radix ∧ w s < s.val.radix)
    (bal : ∀ s, v s + w s + (trueBit a b s.val.start).val = s.val.value m + s.val.radix * (trueBit a b s.val.stop).val)
    (raw : ∀ j (hj : j∈rawBits T U), 
      let s : tiles T U := ⟨one j,mem_union_right _ (mem_image_of_mem _ hj)⟩
      v s = (one j).value a ∧ w s = (one j).value b) :
    ∃ c d, c+d=m ∧ Off U a c ∧ Off U b d ∧
      (∀ s : tiles T U, s.val.value c=v s ∧ s.val.value d=w s) ∧
      ∀ j∈boundaries (tiles T U) T, trueBit c d j=trueBit a b j := by
  let Q := 2^T
  have pos : 0<Q := pow_pos (by decide) _
  let S := tiles T U
  let put (f : S → ℕ) (h : ∀ s, f s < s.val.radix) (a : ℕ) := Q*(a/Q) + assemble (fun s : S => (⟨f s,h s⟩ : Fin s.val.radix))
  have put_hi (f) (h) (a) : put f h a / Q = a/Q := by
    simp only [put]; rw [Nat.mul_add_div pos,Nat.div_eq_of_lt (assemble_lt ht _),Nat.add_zero]
  have get (f) (h) (a) (s : S) : s.val.value (put f h a) = f s := by
    simp only [put,Q]; rw [value_macro _ (ht.1 _ s.property).2.2]
    exact congrArg Fin.val (congrFun (digits_assemble ht (fun s : S => (⟨f s,h s⟩ : Fin s.val.radix))) s)
  let c := put v (fun s => (fits s).1) a
  let d := put w (fun s => (fits s).2) b
  have vc (s : S) : s.val.value c = v s := get ..
  have vd (s : S) : s.val.value d = w s := get ..
  have hc : c/Q=a/Q := put_hi ..
  have hd : d/Q=b/Q := put_hi ..
  have allBal : ∀ j : Boundary S T, E66CarryProduct.Balanced c d m j.val (trueBit a b j.val).val :=
    boundary_induction ht _ (by simp [E66CarryProduct.Balanced,trueBit,bottom,Nat.mod_one]) (fun s ih =>
      (balance_step s.val ih).mpr (by simpa only [vc,vd,startAt,stopAt] using bal s))
  refine ⟨c,d,?_,off_of_raw hc.symm (fun j hj => ((raw j hj).1.symm.trans (vc _).symm)),
    off_of_raw hd.symm (fun j hj => ((raw j hj).2.symm.trans (vd _).symm)),fun s => ⟨vc s,vd s⟩,?_⟩
  · have hh := allBal (top S T); have hh' := balanced_sum hab T
    change c%Q+d%Q=m%Q+Q*_ at hh
    change a%Q+b%Q=n%Q+Q*_ at hh'
    change n/Q=m/Q at hi
    have eq₁ := Nat.mod_add_div c Q; rw [hc] at eq₁
    have eq₂ := Nat.mod_add_div d Q; rw [hd] at eq₂
    have eq₃ := Nat.mod_add_div n Q; rw [hi] at eq₃
    change c%Q+d%Q=m%Q+Q*(trueBit a b T).val at hh
    linarith [Nat.mod_add_div a Q,Nat.mod_add_div b Q,Nat.mod_add_div m Q]
  · intro j hj
    have eq := allBal ⟨j,hj⟩
    apply Fin.ext; change (c%2^j+d%2^j)/2^j = _
    change c%2^j+d%2^j=m%2^j+2^j*(trueBit a b j).val at eq
    rw [eq,Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt (Nat.mod_lt _ (by positivity)),Nat.zero_add]

end E66ProfilePhysical
