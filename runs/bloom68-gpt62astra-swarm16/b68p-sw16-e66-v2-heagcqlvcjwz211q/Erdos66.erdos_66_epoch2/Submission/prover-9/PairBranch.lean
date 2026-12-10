import Submission.GlobalRaw

/-! # Branching bounds for a pair of arbitrary raw contexts

Only the common active digits can create new representations. Project the first
summand of each representation to its residue modulo progressively larger digit
periods. Given this residue, both the second residue and incoming carry are
fixed. If at most one operand has an active digit, the new residue is unique. -/

namespace Erdos66.Window
open Finset Erdos66.Carry

/-- The incoming carry at modulus `r` in `x+(n-x)=n`, read from the low
residue of the first summand alone. -/
def cin (r n x : ℕ) : Fin 2 := if n%r < x%r then 1 else 0

theorem quotient_sum {r x y n : ℕ} (hr : 0<r) (h : x+y=n) :
    x/r + y/r + (cin r n x : ℕ) = n/r := by
  have e : n=(x%r+y%r)+r*(x/r+y/r) := by
    rw [Nat.mul_add]; have e1 := Nat.mod_add_div x r; have e2 := Nat.mod_add_div y r; omega
  have hm : n%r = (x%r+y%r)%r := by rw [e, Nat.add_mul_mod_self_left]
  have hd : n/r = (x%r+y%r)/r+(x/r+y/r) := by rw [e, Nat.add_mul_div_left _ _ hr]
  have hx := Nat.mod_lt x hr
  have hy := Nat.mod_lt y hr
  have hc : (x%r+y%r)/r < 2 := (Nat.div_lt_iff_lt_mul hr).mpr (by omega)
  by_cases h0 : x%r+y%r < r
  · rw [Nat.mod_eq_of_lt h0] at hm
    simp [cin, show ¬ n%r < x%r by omega,hd, Nat.div_eq_of_lt h0]
  · have h1 : (x%r+y%r)/r = 1 := by
      have := (Nat.le_div_iff_mul_le hr).mpr (show 1*r ≤ x%r+y%r by omega); omega
    have hall : (x%r+y%r)%r = x%r+y%r-r := by
      rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h0)]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hall] at hm
    simp [cin, show n%r < x%r by omega,hd,h1]; omega

namespace Radix
variable (b : Radix)

theorem digit_add {x y n : ℕ} (h : x+y=n) (j : ℕ) :
    (b.digit x j+b.digit y j+(cin (b.period j) n x:ℕ))%b.base j=b.digit n j := by
  have hd := congrArg (· % b.base j) (quotient_sum (b.width_pos 0 j) h)
  dsimp [digit]
  calc
    _ = ((x/b.period j+y/b.period j) % b.base j + (cin (b.period j) n x : ℕ)) % b.base j := by
      rw [Nat.add_mod (x/b.period j) (y/b.period j), Nat.mod_add_mod]
    _ = _ := by rwa [Nat.mod_add_mod]

theorem mod_period_succ (n j : ℕ) : n % b.period (j+1) = n % b.period j + b.period j * b.digit n j := by
  rw [b.period_succ, Nat.mod_mul]; rfl

theorem digit_of_lower {x l j : ℕ} (h : j<l) : b.digit (x % b.period l) j = b.digit x j := by
  have hd (z : ℕ) : z % b.period (j+1) / b.period j = b.digit z j := by
    rw [b.period_succ, Nat.mod_mul_right_div_self]; rfl
  rw [← hd, Nat.mod_mod_of_dvd x (b.period_dvd h), hd]

theorem digit_of_upper {x h j : ℕ} (hle : h≤j) :
    b.digit (x/b.period h*b.period h) j = b.digit x j := by
  obtain ⟨f,hf⟩ := b.period_dvd hle
  have hp := b.width_pos 0 h
  change (x/b.period h*b.period h)/b.period j%b.base j=x/b.period j%b.base j
  rw [hf, ← Nat.div_div_eq_div_mul, ←Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hp]

end Radix

/-- Root rows, viewed modulo the digit radix (all terminal carry values combined). -/
def choices (r : ℕ) (A B : Finset ℕ) (n : ℕ) (i : Fin 2) :=
  (A ×ˢ B).filter (fun p => (p.1+p.2+(i:ℕ))%r = n)

theorem card_choices {r n : ℕ} {A B : Finset ℕ} (hA : ∀a∈A,a<r) (hB : ∀b∈B,b<r) (hn : n<r) (i : Fin 2) :
    #(choices r A B n i) = ∑ o, kernel r A B n i o := by
  rw [choices,card_filter,sum_product,Fin.sum_univ_two]
  simp only [kernel,← sum_add_distrib,Fin.val_zero,Fin.val_one,Nat.mul_zero,Nat.add_zero,Nat.mul_one]
  refine sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => ?_))
  have hi := i.isLt
  have hlt : a+b+(i:ℕ)<r+r := by have := hA a ha; have := hB b hb; omega
  have hh : 0<r := by omega
  by_cases h : a+b+(i:ℕ)<r
  · simp [Nat.mod_eq_of_lt h,show ¬a+b+(i:ℕ)=n+r by omega]
  · rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt h),Nat.mod_eq_of_lt (by omega)]
    simp [show ¬a+b+(i:ℕ)=n by omega, show (a+b+(i:ℕ)-r=n) ↔ a+b+(i:ℕ)=n+r by omega]

theorem card_choices_single_left {r : ℕ} (a : ℕ) {B : Finset ℕ} (hB : ∀ b∈B, b<r) (n : ℕ) (i : Fin 2) :
    #(choices r {a} B n i) ≤ 1 := by
  refine card_le_one.mpr ?_
  rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw
  simp only [choices,mem_filter,mem_product,mem_singleton] at hxy hzw
  rcases hxy with ⟨⟨ex,hy⟩,ey⟩; rcases hzw with ⟨⟨ez,hw⟩,ew⟩
  subst x; subst z
  have hh : a+y+(i:ℕ)≡a+w+(i:ℕ) [MOD r] := ey.trans ew.symm
  have := (hh.add_right_cancel' i).add_left_cancel' a
  congr 1; exact this.eq_of_lt_of_lt (hB _ hy) (hB _ hw)

theorem card_choices_single_right {r : ℕ} (b : ℕ) {A : Finset ℕ} (hA : ∀ a∈A, a<r) (n : ℕ) (i : Fin 2) :
    #(choices r A {b} n i) ≤ 1 := by
  refine card_le_one.mpr ?_
  rintro ⟨x,y⟩ hxy ⟨z,w⟩ hzw
  simp only [choices,mem_filter,mem_product,mem_singleton] at hxy hzw
  rcases hxy with ⟨⟨hx,ey⟩,ex⟩; rcases hzw with ⟨⟨hz,ew⟩,ez⟩
  subst y; subst w
  have hh : x+b+(i:ℕ)≡z+b+(i:ℕ) [MOD r] := ex.trans ez.symm
  have := (hh.add_right_cancel' i).add_right_cancel' b
  congr 1; exact this.eq_of_lt_of_lt (hA _ hx) (hA _ hz)

namespace Layout
variable (S : Layout)

def middle (v : Raw) : Finset ℕ := Ico (S.lo v.era) (S.lo v.era+S.len v.era)

def allDigits (D : Raw → Table S.radix) (v : Raw) (j : ℕ) : Finset ℕ :=
  if j ∈ S.middle v then (D v).digits j else
  { S.radix.digit (if j < S.lo v.era then v.low else v.top*S.U v.era) j }

theorem allDigits_lt {D : Raw → Table S.radix} {v : Raw} {j z : ℕ} (hz : z∈S.allDigits D v j) :
    z<S.radix.base j := by
  rw [allDigits] at hz
  split at hz
  · exact (D v).digit_lt hz
  · exact (mem_singleton.mp hz) ▸ S.radix.digit_lt _ _

theorem digit_mem_all {D : Raw → Table S.radix} {v : Raw} {x : ℕ} (hv : S.valid v)
    (hx : x ∈ rawSet S.lo S.len D v) (j : ℕ) : S.radix.digit x j∈S.allDigits D v j := by
  obtain ⟨hl,hds,ht⟩ := ((D v).fiber_iff _ _ _ _ _ hv.1).mp hx
  rw [allDigits]
  split_ifs with hm ha
  · exact hds j (mem_Ico.mp hm).1 (mem_Ico.mp hm).2
  · have := S.radix.digit_of_lower (x:=x) ha
    simpa [hl,eq_comm] using this
  · have : S.lo v.era+S.len v.era≤j := by simp only [middle,mem_Ico] at hm; omega
    have := S.radix.digit_of_upper (x:=x) this
    simpa [ht,U,eq_comm] using this

/-- Ordered representations between two fixed raw contexts and two tables. -/
def reps (D E : Raw → Table S.radix) (v w : Raw) (n : ℕ) : Finset (ℕ×ℕ) :=
  (((rawSet S.lo S.len D v) ×ˢ (rawSet S.lo S.len E w)).filter (fun a => a.1+a.2=n))

theorem weight_eq_card (D E : Raw → Table S.radix) (v w : Raw) (n : ℕ) :
    kernel 1 (rawSet S.lo S.len D v) (rawSet S.lo S.len E w) n 0 0 = #(S.reps D E v w n) := by
  simp [kernel_eq_card,reps]

/-- The digit pair of any representation must be one of the modular row solutions. -/
theorem digits_in_choices {D E : Raw → Table S.radix} {v w : Raw} (hv : S.valid v) (hw : S.valid w)
    {n : ℕ} {q : ℕ×ℕ} (hq : q ∈ S.reps D E v w n) (j : ℕ) :
    (S.radix.digit q.1 j,S.radix.digit q.2 j) ∈ choices (S.radix.base j) (S.allDigits D v j) (S.allDigits E w j)
      (S.radix.digit n j) (cin (S.radix.period j) n q.1) := by
  rcases mem_filter.mp hq with ⟨hm,he⟩
  exact mem_filter.mpr ⟨mem_product.mpr ⟨S.digit_mem_all hv (mem_product.mp hm).1 j,
    S.digit_mem_all hw (mem_product.mp hm).2 j⟩, S.radix.digit_add he j⟩


/-- Outside the common window one digit is already fixed by its raw key. -/
theorem cards_outside_one {D E : Raw → Table S.radix} {v w : Raw} {j : ℕ}
    (hout : j ∉ S.middle v ∩ S.middle w) (n : ℕ) (i : Fin 2) :
    #(choices (S.radix.base j) (S.allDigits D v j) (S.allDigits E w j) n i) ≤ 1 := by
  by_cases h : j ∈ S.middle v
  · have h' : j ∉ S.middle w := fun hw => hout (mem_inter.mpr ⟨h,hw⟩)
    rw [show S.allDigits E w j={S.radix.digit (if j < S.lo w.era then w.low else w.top*S.U w.era) j} by
      simp [allDigits,h']]
    exact card_choices_single_right _ (fun _ h => S.allDigits_lt h) _ _
  · rw [show S.allDigits D v j={S.radix.digit (if j < S.lo v.era then v.low else v.top*S.U v.era) j} by
      simp [allDigits,h]]
    exact card_choices_single_left _ (fun _ h => S.allDigits_lt h) _ _

theorem cards_inside {D E : Raw → Table S.radix} {v w : Raw} {j : ℕ}
    (hin : j ∈ S.middle v ∩ S.middle w) (n : ℕ) (i : Fin 2) :
    #(choices (S.radix.base j) (S.allDigits D v j) (S.allDigits E w j) (S.radix.digit n j) i) =
    ∑ o, kernel (S.radix.base j) ((D v).digits j) ((E w).digits j) (S.radix.digit n j) i o := by
  simp only [mem_inter] at hin
  rw [card_choices (fun _ h => S.allDigits_lt h) (fun _ h => S.allDigits_lt h) (S.radix.digit_lt n j)]
  simp [allDigits, hin]

private def heads (s : Finset (ℕ×ℕ)) (r : ℕ) := s.image fun q => q.1%r

private theorem heads_last (v w : Raw) (D E : Raw → Table S.radix) (n : ℕ) (hv : S.valid v) :
    #(heads (S.reps D E v w n) (S.U v.era)) = #(S.reps D E v w n) := by
  apply card_image_of_injOn
  intro p hp q hq eqs
  obtain ⟨hp0,hpn⟩ := mem_filter.mp (show p ∈ S.reps D E v w n from hp)
  obtain ⟨hq0,hqn⟩ := mem_filter.mp (show q ∈ S.reps D E v w n from hq)
  have hpd := ((D v).mem_fiber _ _ _ _ p.1 hv.1).mp (mem_product.mp hp0).1
  have hqd := ((D v).mem_fiber _ _ _ _ q.1 hv.1).mp (mem_product.mp hq0).1
  have ehi : p.1/S.U v.era=q.1/S.U v.era := hpd.2.2.trans hqd.2.2.symm
  have e0 : p.1 % S.U v.era=q.1%S.U v.era := eqs
  have pe : p.1=q.1 := by
    have h1 := Nat.mod_add_div p.1 (S.U v.era)
    have h2 := Nat.mod_add_div q.1 (S.U v.era)
    rw [ehi,e0,h2] at h1
    exact h1.symm
  exact Prod.ext pe (by omega)

private theorem heads_step {D E : Raw → Table S.radix} {v w : Raw} (hv : S.valid v) (hw : S.valid w)
    (n j d : ℕ) (hd : ∀ i : Fin 2,
      #(choices (S.radix.base j) (S.allDigits D v j) (S.allDigits E w j) (S.radix.digit n j) i) ≤ d) :
    #(heads (S.reps D E v w n) (S.radix.period (j+1))) ≤ #(heads (S.reps D E v w n) (S.radix.period j))*d := by
  classical
  let T := S.reps D E v w n
  let r := S.radix.period j
  let F (u : ℕ) := (choices (S.radix.base j) (S.allDigits D v j) (S.allDigits E w j) (S.radix.digit n j)
      (cin r n u)).image (fun z => u+r*z.1)
  have hcov : heads T (S.radix.period (j+1)) ⊆ (heads T r).biUnion F := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    refine mem_biUnion.mpr ⟨p.1%r, mem_image.mpr ⟨p,hp,rfl⟩, ?_⟩
    refine mem_image.mpr ⟨(S.radix.digit p.1 j,S.radix.digit p.2 j), ?_,(S.radix.mod_period_succ ..).symm⟩
    simpa [r,cin] using S.digits_in_choices hv hw hp j
  calc
    _ ≤ #((heads T r).biUnion F) := card_le_card hcov
    _ ≤ ∑ u ∈ heads T r, #(F u) := card_biUnion_le
    _ ≤ ∑ _ ∈ heads T r, d := sum_le_sum (fun _ _ => card_image_le.trans (hd _))
    _ = _ := by simp [T,r]

/-- Uniform representation cap in every frame pair; the exponent is only the
number of shared active positions, with NO factor for mismatched windows. -/
theorem weight_le_pow_overlap (D E : Raw → Table S.radix) (v w : Raw) (n : ℕ)
    (hv : S.valid v) (hw : S.valid w)
    (hrows : ∀ j ∈ S.middle v ∩ S.middle w, ∀ i : Fin 2,
      ∑ o, kernel (S.radix.base j) ((D v).digits j) ((E w).digits j) (S.radix.digit n j) i o ≤ 2) :
    kernel 1 (rawSet S.lo S.len D v) (rawSet S.lo S.len E w) n 0 0 ≤ 2 ^ #(S.middle v ∩ S.middle w) := by
  classical
  let T := S.reps D E v w n
  let F := S.middle v ∩ S.middle w
  have h (m : ℕ) : #(heads T (S.radix.period m)) ≤ ∏ j ∈ range m, (if j∈F then 2 else 1 : ℕ) := by
    induction m with
    | zero =>
      simp only [prod_range_zero]
      apply card_le_one.mpr
      rintro a ha b hb
      obtain ⟨q,_,rfl⟩ := mem_image.mp ha
      obtain ⟨q',_,rfl⟩ := mem_image.mp hb
      simp [Radix.period,Radix.width,Nat.mod_one]
    | succ m ih =>
      rw [prod_range_succ]
      refine (S.heads_step hv hw n m _ ?_).trans (Nat.mul_le_mul_right _ ih)
      intro i
      split_ifs with hm
      · rw [S.cards_inside hm n i]; exact hrows _ hm i
      · exact S.cards_outside_one hm _ _
  rw [weight_eq_card, ← S.heads_last v w D E n hv]
  refine (h _).trans ?_
  rw [prod_ite]
  simp only [prod_const_one, mul_one, prod_const]
  apply Nat.pow_le_pow_right (by decide) (card_le_card (fun j hj => (mem_filter.mp hj).2))

/-- A globally multiple frame marks EVERY contributing pair on at least one
shared field coordinate, at its actual incoming carry. This justifies bounding
heavy mass by the first-moment sum over marked coordinates. -/
theorem mark_of_multiple {D E : Raw → Table S.radix} {v w : Raw} {n : ℕ}
    (hv : S.valid v) (hw : S.valid w) (hmulti : 1 < kernel 1 (rawSet S.lo S.len D v) (rawSet S.lo S.len E w) n 0 0)
    {p : ℕ×ℕ} (hp : p∈S.reps D E v w n) :
    ∃ j ∈ S.middle v ∩ S.middle w,
      1 < ∑ o, kernel (S.radix.base j) ((D v).digits j) ((E w).digits j) (S.radix.digit n j)
        (cin (S.radix.period j) n p.1) o := by
  classical
  by_contra! h
  have hc (j : ℕ) : #(choices (S.radix.base j) (S.allDigits D v j) (S.allDigits E w j) (S.radix.digit n j)
      (cin (S.radix.period j) n p.1)) ≤ 1 := by
    by_cases hj : j∈S.middle v ∩ S.middle w
    · rw [S.cards_inside hj]; exact h j hj
    · exact S.cards_outside_one hj _ _
  have forced {q : ℕ×ℕ} (hq : q∈S.reps D E v w n) (j : ℕ) : q.1%S.radix.period j=p.1%S.radix.period j := by
    induction j with
    | zero => simp [Radix.period,Radix.width,Nat.mod_one]
    | succ j ih =>
      have hh := S.digits_in_choices hv hw hq j
      have hi : cin (S.radix.period j) n q.1 = cin (S.radix.period j) n p.1 := by simp [cin,ih]
      rw [hi] at hh
      have ht := card_le_one.mp (hc j) _ hh _ (S.digits_in_choices hv hw hp j)
      simp only [Prod.mk.injEq] at ht
      rw [S.radix.mod_period_succ, S.radix.mod_period_succ,ih,ht.1]
  rw [S.weight_eq_card,←S.heads_last v w D E n hv] at hmulti
  apply hmulti.not_ge
  apply card_le_one.mpr
  rintro a ha b hb
  obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hb
  exact (forced hq _).trans (forced hr _).symm


theorem weight_le_pow_len (D E : Raw → Table S.radix) (v w : Raw) (n : ℕ)
    (hv : S.valid v) (hw : S.valid w)
    (hrows : ∀ j ∈ S.middle v ∩ S.middle w, ∀ i : Fin 2,
      ∑ o, kernel (S.radix.base j) ((D v).digits j) ((E w).digits j) (S.radix.digit n j) i o ≤ 2) :
    kernel 1 (rawSet S.lo S.len D v) (rawSet S.lo S.len E w) n 0 0 ≤
    2 ^ min (S.len v.era) (S.len w.era) := by
  refine (S.weight_le_pow_overlap _ _ _ _ _ hv hw hrows).trans
    (Nat.pow_le_pow_right (by decide) (le_min ?_ ?_))
  · simpa [middle] using card_le_card (show S.middle v ∩ S.middle w ⊆ S.middle v from inter_subset_left)
  · simpa [middle] using card_le_card (show S.middle v ∩ S.middle w ⊆ S.middle w from inter_subset_right)

def markedAt (D E : Raw → Table S.radix) (v w : Raw) (n x j : ℕ) : Prop :=
  1 < ∑ o, kernel (S.radix.base j) ((D v).digits j) ((E w).digits j) (S.radix.digit n j)
        (cin (S.radix.period j) n x) o

/-- Pointwise bound on heavy mass by the sum, over shared marked coordinates,
of the number of representations marked there. -/
theorem heavy_le_sum_marks (D E : Raw → Table S.radix) (v w : Raw) (n : ℕ)
    (hv : S.valid v) (hw : S.valid w) :
    (if 1 < #(S.reps D E v w n) then #(S.reps D E v w n) else 0) ≤
      ∑ j ∈ S.middle v ∩ S.middle w, #((S.reps D E v w n).filter
        (fun p => @decide (S.markedAt D E v w n p.1 j) (Classical.propDecidable _))) := by
  classical
  split_ifs with hm
  · rw [← S.weight_eq_card] at hm
    simp only [card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ S.reps D E v w n, 1 := by simp
      _ ≤ _ := sum_le_sum (fun p hp => by
        obtain ⟨j,hj,h⟩ := S.mark_of_multiple hv hw hm hp
        have hh : S.markedAt D E v w n p.1 j := h
        exact (by simpa [hh] using (single_le_sum (f := fun k => if S.markedAt D E v w n p.1 k then 1 else 0)
          (fun _ _ => Nat.zero_le _) hj)))
  · exact Nat.zero_le _

/-- A nonzero raw pair lies in complementary low residue classes at **any**
modulus dividing both low periods (in particular their minimum when nested). -/
theorem low_modEq_of_nonzero {D E : Raw → Table S.radix} {v w : Raw} {n m : ℕ}
    (hv : S.valid v) (hw : S.valid w) (d1 : m ∣ S.L v.era) (d2 : m ∣ S.L w.era)
    (hk : kernel 1 (rawSet S.lo S.len D v) (rawSet S.lo S.len E w) n 0 0 ≠ 0) :
    v.low + w.low ≡ n [MOD m] := by
  rw [S.weight_eq_card] at hk
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hk)
  obtain ⟨hm,hn⟩ := mem_filter.mp hp
  obtain ⟨h1,h2⟩ := mem_product.mp hm
  have h1l := ((D v).mem_fiber _ _ _ _ p.1 hv.1).mp h1 |>.1
  have h2l := ((E w).mem_fiber _ _ _ _ p.2 hw.1).mp h2 |>.1
  have hll : v.low ≡ p.1 [MOD m] := by change v.low%m=p.1%m; rw [←h1l,Nat.mod_mod_of_dvd _ d1]
  have hlr : w.low ≡ p.2 [MOD m] := by change w.low%m=p.2%m; rw [←h2l,Nat.mod_mod_of_dvd _ d2]
  rw [←hn]; exact hll.add hlr

end Layout
end Erdos66.Window
