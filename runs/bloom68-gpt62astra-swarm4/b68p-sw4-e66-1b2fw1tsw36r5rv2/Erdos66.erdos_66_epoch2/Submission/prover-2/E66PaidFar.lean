import Submission.E66PaidRows
import Submission.E66FarGlobal

/-! # The raw far tail from the physical row bill -/
noncomputable section
namespace E66PaidFar
open E66Layout E66Layout.SitePlan E66Calendar E66PhysicalPay E66Incidence E66RowLocal
open E66FarGlobal E66Near E66NearCaps E66Certificate Finset Filter

variable {P : SitePlan} {C : Shape} {T : E66Time.Calendar} {f : Bill}

private theorem round_eq (C : Shape) (t : ℕ) : C.roundOf t = E66Time.round C.count t := by
  apply (C.roundOf_eq_iff ..).mpr
  simpa only [Shape.first_eq_sum,E66Time.first] using E66Time.round_bounds C.count_pos t

private theorem four_quarter {k n : ℕ} (hk : 4 ≤ k) (hn : n ∈ band k) : 4*E66Medium.quarter k ≤ n := by
  calc 4*E66Medium.quarter k = 2^(k/4+2) := by rw [pow_add]; exact Nat.mul_comm ..
       _ ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
       _ ≤ n := (mem_Ico.mp hn).1

private theorem right_window {k n b : ℕ} (hk : 4 ≤ k) (hn : n ∈ band k) (hb : b ∈ Icc (n/2) n) :
    Window k b := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hb
  have := four_quarter hk hn
  exact ⟨show E66Medium.quarter k ≤ b by omega,hi.trans_lt (mem_Ico.mp hn).2⟩

/-- At a paid midpoint the macro index is positive, so its macro floor is at
least half the midpoint. This uses the period of the midpoint itself. -/
private theorem central_lower {k n : ℕ} {menu : Finset ℕ} (dy : E66Medium.Dyad P k menu)
    (hk : 4 ≤ k) (hn : n ∈ band k) : E66Medium.quarter k ≤ centralStart P n := by
  have mid := right_window hk hn (mem_Icc.mpr ⟨le_rfl,Nat.div_le_self n 2⟩)
  have pos : 0 < midIdx P n := (Nat.two_pow_pos _).trans_le (dy.age _ mid.1 mid.2)
  have hq := Nat.le_mul_of_pos_left (midQ P n) pos
  have hx := mid_lt_next P n
  rw [add_mul,one_mul] at hx
  exact (show E66Medium.quarter k ≤ midIdx P n * midQ P n by have := four_quarter hk hn; omega).trans
    (le_max_right ..)

private theorem tag_bound (pay : Paid P C f) : E66Time.PolyBound f.tags := by
  obtain ⟨r₀,hr₀⟩ := eventually_atTop.mp pay.tag_poly
  let c := (range r₀).sup f.tags + 1
  refine ⟨c,1,fun r => ?_⟩
  rw [pow_one]
  by_cases h : r₀ ≤ r
  · exact (hr₀ r h).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · have small := le_sup (f := f.tags) (mem_range.mpr (Nat.lt_of_not_ge h))
    exact (small.trans (Nat.le_succ _)).trans (Nat.le_mul_of_pos_right c (Nat.succ_pos r))

private theorem bills (pay : Paid P C f) : Polylog f.m ∧ Polylog f.b := by
  have h : ∀ᶠ k : ℕ in atTop, f.m k ≤ k.log2+1 ∧ f.b k ≤ k.log2+1 := by
    filter_upwards [pay.cost] with k hk
    have prod : (f.m k+1)*(f.b k+1) ≤ k.log2+1 :=
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos ((f.u k)^12))).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos (f.p k))).trans hk)
    exact ⟨(Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans prod),
      (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans prod)⟩
  have lin : E66Time.PolyBound (fun r : ℕ => r+1) := ⟨1,1,by simp⟩
  exact ⟨⟨_,lin,h.mono fun _ v => v.1⟩,⟨_,lin,h.mono fun _ v => v.2⟩⟩

/-- Central cells keep every old link. In a far cell the old row loses exactly
its first twelve physical links, the same twelve used for its tested product. -/
theorem localCells (g : Grid P) (pay : Paid P C f) (sched : P.layout = C.layout)
    (active : ∀ t, firstLinks (P.layout t) 32 ⊆ P.active t)
    (h : CalendarOK P T C.level) (counts : T.N = C.count) :
    Local P T C.level f.tags (Policy.few P.layout) (fun _ _ _ _ => ∅)
      (fun _ _ => Policy.farDel P.layout) f.m f.b := by
  classical
  have rounds (t : ℕ) : E66Time.round T.N t = C.roundOf t := counts ▸ (round_eq C t).symm
  have dy := E66Medium.eventually_dyad_of_time h.era h.period h.geometry h.level_le h.pieces h.epochs h.waits h.space
  filter_upwards [dy,pay.sites,eventually_ge_atTop 4] with k dk sites hk n hn
  have ends {a : ℕ} (lo : E66Medium.quarter k ≤ a) (ord : a < n-a) :
      AtSite P C f k a ∧ AtSite P C f k (n-a) := by
    have hi := (Nat.sub_le n a).trans_lt (mem_Ico.mp hn).2
    exact ⟨sites _ ⟨lo,ord.trans hi⟩,sites _ ⟨lo.trans ord.le,hi⟩⟩
  have cen {a : ℕ} (ha : a ∈ central P n) : a < n-a := by
    have hi : a < (n+1)/2 := (mem_Ico.mp ha).2; omega
  let S := far P n k (Policy.few P.layout)
  have win {a : ℕ} (ha : a ∈ S) := far_sub P n k (Policy.few P.layout) ha
  have farEnds {a : ℕ} (ha : a ∈ S) := ends (mem_Ico.mp (win ha)).1 (E66Medium.ordered (win ha))
  refine ⟨fun _ _ => sched ▸ C.layout_regular _,fun b hb => ⟨pay.tag_pos _,(sites b (right_window hk hn hb)).tag⟩,
    ?_,?_,?_,all_units g S _,?_⟩
  · apply cap_sparse (fun a ha => (cen ha).le.trans (Nat.sub_le ..))
    intro a ha
    obtain ⟨hx,hy⟩ := ends ((central_lower dk hk hn).trans (mem_Ico.mp ha).1) (cen ha)
    exact ⟨f.u k,(nativeAt g pay sched hx hy).central sched (h.era_mono (cen ha).le),hx.raw⟩
  · intro a _; rw [rounds]; exact ⟨pay.tag_pos _,pay.tag_round _⟩
  · apply cap_sparse (fun a ha => (E66Medium.ordered (win ha)).le.trans (Nat.sub_le ..))
    intro a ha
    obtain ⟨hx,hy⟩ := farEnds ha
    exact ⟨f.u k,(nativeAt g pay sched hx hy).far sched (h.era_mono (E66Medium.ordered (win ha)).le)
      (mem_filter.mp ha).2,hx.raw⟩
  · intro d e occ
    obtain ⟨a,ha⟩ := occ
    obtain ⟨hs,h₁,h₂⟩ : a ∈ S ∧ P.addr a = d ∧ P.addr (n-a) = e := mem_filter.mp ha
    subst d; subst e
    rw [rounds]
    exact (farEnds hs).1.far_tested sched (active _)

/-- The actual uncovered-pool tail. Round counts identify the two calendar
decoders; no degree, inverse-slot estimate or probabilistic premise is needed. -/
theorem rawTail (g : Grid P) (pay : Paid P C f) (sched : P.layout = C.layout)
    (active : ∀ t, firstLinks (P.layout t) 32 ⊆ P.active t)
    (h : CalendarOK P T C.level) (counts : T.N = C.count) :
    RawTail P (R P (Policy.few P.layout)) := by
  obtain ⟨hm,hb⟩ := bills pay
  apply rareTail_of_slots h (tag_bound pay) (localCells g pay sched active h counts) hm hb hb
  filter_upwards [pay.sites,eventually_ge_atTop 4] with k sites hk n hn t ht
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ht
  have hx := sites b (right_window hk hn hb)
  exact ⟨f.u k,fun e he => (wraps_eq P e).le.trans (hx.wrap_link sched he),hx.inverse_raw⟩

end E66PaidFar
