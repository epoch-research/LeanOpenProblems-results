import Submission.E66ProfileRebuild

/-! The finite target deck. The high words in the header are *quotients*,
never a full target or site. The collision switches cost one bit per local
address per protected link; no enumeration of all pairs enters its size. -/
set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
namespace E66ProfilePhysical
open E66Cohort E66Layout E66CarryProduct E66PrimeChart E66ChartHeader Finset
open scoped Classical

def eraStart (P : SitePlan) (x : ℕ) := Nat.find (show ∃ y, P.era y=P.era x from ⟨x,rfl⟩)
def center (P : SitePlan) (n : ℕ) := max (eraStart P (n/2)) (P.idx (P.era (n/2)) (n/2)*(P.layout (P.era (n/2))).period)
def near (P : SitePlan) (n k : ℕ) := Ico (E66Time.nearStart k) (center P n)

theorem center_le (P : SitePlan) (n : ℕ) : center P n≤n/2 := max_le (Nat.find_min' _ rfl) (Nat.div_mul_le_self ..)

def rawAtom (u : Slot) : Atom := ⟨2^u.start,u.radix,u.radix_pos⟩
namespace Atlas
variable (A : Atlas)
abbrev Header (L : ℕ) := Head A.M (L/2^A.topBits+1) 1 (fun j : A.raw => rawAtom (one j.val)) (fun u : A.slots => native A.P.toNative u.val)

def head (L n : ℕ) : A.Header L := read A.Mpos L (2^A.topBits) n (fun _ => n) _ _

abbrev Flags (s : ℕ) := (e : ↥(Predicate.protect A.P s)) → Addr A.M → Bool

def flags (s t n : ℕ) (bad : Predicate.Test) : A.Flags s := fun e q => decide (bad e.val (q.1.val%A.P.tagMod s)
  (rightTag A.M n q.1.val (A.P.tagMod t)) n q.2.1 q.2.2)

abbrev RowDeck {req : Requests} (F : Factory req) := (e : A.stable) → Addr A.M → Fin 2 → Option (Glyph (F.colors e.val.bits) (F.colors e.val.bits) 1)

/-- Finite space for one chart, independent of both target and shifts. -/
abbrev Code {req : Requests} (F : Factory req) (L : ℕ) :=
  Fin (L/(A.P.layout A.l).period+1) × A.Header L × A.RowDeck F × A.Flags A.l × A.Flags A.r

/-- Closed formula on the *literal* native geometry, not the cardinality
of a family of oracle outputs. -/
def cost {req : Requests} (F : Factory req) (L : ℕ) :=
  (L/(A.P.layout A.l).period+1) * (A.M * ((L/2^A.topBits+1) *
    (2^A.raw.card * ∏ u : A.slots, (A.P.guard u.val.bits * (native A.P.toNative u.val).cap)^2))) *
  ((∏ e : A.stable, ((F.colors e.val.bits * F.colors e.val.bits * (6*3*3)^2+1)^2)^(16*A.M)) *
    ((2^(16*A.M))^(Predicate.protect A.P A.l).card * (2^(16*A.M))^(Predicate.protect A.P A.r).card))

theorem card_code {req : Requests} (F : Factory req) (L : ℕ) : Fintype.card (A.Code F L)=A.cost F L := by
  have hH : Fintype.card (A.Header L) = A.M*((L/2^A.topBits+1)*(2^A.raw.card * ∏ u : A.slots, (A.P.guard u.val.bits*(native A.P.toNative u.val).cap)^2)) := by
    unfold Header; rw [card_head]; simp only [pow_one,rawAtom,one,Slot.radix,prod_const,card_univ,Fintype.card_coe,native]
  have co : Fintype.card Ordering=3 := by decide
  simp only [Code,Fintype.card_prod,Fintype.card_fin,hH,RowDeck,Flags,Fintype.card_pi,Fintype.card_option,
    co,Fintype.card_bool,prod_const,card_univ,pow_one,Fintype.card_coe,cost]; ring

structure Like {req : Requests} (F : Factory req) (z : Policy) (bad : Predicate.Test) (n m : ℕ) : Prop where
  hi : n/2^A.topBits=m/2^A.topBits
  edgeCut : center A.P n/(A.P.layout A.l).period=center A.P m/(A.P.layout A.l).period
  wide : n%A.M=m%A.M
  raw : ∀ j∈A.raw, (one j).value n=(one j).value m
  head : ∀ u∈A.slots, ∀ c, (native A.P.toNative u).read n c=(native A.P.toNative u).read m c
  rows : ∀ e∈A.stable, ∀ q,localRow F z A.l A.r A.M n e q=localRow F z A.l A.r A.M m e q
  left : A.flags A.l A.r n bad=A.flags A.l A.r m bad
  right : A.flags A.r A.l n bad=A.flags A.r A.l m bad

def encode {req : Requests} (F : Factory req) (z : Policy) (bad : Predicate.Test) (L n : ℕ) : A.Code F L :=
  (⟨(min (center A.P n) L)/(A.P.layout A.l).period,Nat.lt_succ_of_le (Nat.div_le_div_right (min_le_right ..))⟩,
    A.head L n,fun e => localRow F z A.l A.r A.M n e.val,A.flags A.l A.r n bad,A.flags A.r A.l n bad)

theorem like_of_eq {req : Requests} {F : Factory req} {z : Policy} {bad : Predicate.Test} {L n m : ℕ}
    (hn : n≤L) (hm : m≤L) (he : A.encode F z bad L n=A.encode F z bad L m) : A.Like F z bad n m := by
  have hH : A.head L n=A.head L m := congrArg (fun t => t.2.1) he
  have wordeq := congrArg (fun t : A.Header L => t.2 0) hH
  change word L (2^A.topBits) (min n L) (min_le_right ..) _ _ = word L _ (min m L) (min_le_right ..) _ _ at wordeq
  have hc := congrArg (fun v : A.Code F L => v.1.val) he
  change (min (center A.P n) L)/_=(min (center A.P m) L)/_ at hc
  rw [min_eq_left ((center_le ..).trans ((Nat.div_le_self ..).trans hn)),min_eq_left ((center_le ..).trans ((Nat.div_le_self ..).trans hm))] at hc
  refine ⟨?_,hc,congrArg (fun t : A.Header L => t.1.val) hH,?_,?_,?_,congrArg (fun t => t.2.2.2.1) he,congrArg (fun t => t.2.2.2.2) he⟩
  · simpa only [word,min_eq_left hn,min_eq_left hm] using congrArg (fun v => v.1.val) wordeq
  · intro j hj
    have h := congrArg (fun v => (v.2.1 ⟨j,hj⟩).val) wordeq
    simpa only [word,min_eq_left hn,min_eq_left hm,rawAtom,Slot.value,Atom.value] using h
  · intro u hu c
    simpa only [word,min_eq_left hn,min_eq_left hm] using congrArg (fun v => v.2.2 ⟨u,hu⟩ c) wordeq
  · intro e he' q; exact congrArg (fun t : A.Code F L => t.2.2.1 ⟨e,he'⟩ q) he

variable {A} {req : Requests} {F : Factory req} {z : Policy} {bad : Predicate.Test} {n m : ℕ}

theorem Like.target_rep (h : A.Like F z bad n m) {s : ℕ} (reg : (A.P.layout s).Regular)
    (hL : A.stable ⊆ (A.P.layout s).links) {u : Slot} (hu : u∈(A.P.layout s).slots) : A.P.rep u n=A.P.rep u m := by
  by_cases hs : u∈A.slots
  · change u.value n/(A.P.guard u.bits*A.P.prime u.bits)=u.value m/(A.P.guard u.bits*A.P.prime u.bits)
    simpa only [native,Atom.value,Slot.value, E66ChartHeader.Native.read,Fin.val_zero,Nat.mul_zero,Nat.add_zero] using congrArg (fun v => v.2.val) (h.head u hs 0)
  have off := off_of_raw h.hi h.raw
  have eq := off.value u (by
    intro j hj v hv hvj
    have ht := reg.slots_tiling
    have he := (ht.2 j (Nat.zero_le _) (hj.2.trans_le (ht.1 u hu).2.2)).unique ⟨A.slots_in hL hv,hvj⟩ ⟨hu,hj⟩
    exact hs (he ▸ hv))
  exact congrArg (E66Slot.coarse (A.P.guard _) (A.P.prime _)) eq

theorem side_transfer {P : SitePlan} {M s t n m a b c d : ℕ} (A : Atlas) (hP : A.P=P) (hM : M=A.M)
    (bad : Predicate.Test) (hL : P.tagMod s∣M) (hR : P.tagMod t∣M) (sum : a+b=n) (sum' : c+d=m)
    (hz : a%M=c%M) (reps : ∀ u∈(P.layout s).slots, P.rep u a=P.rep u c ∧ P.rep u n=P.rep u m)
    (poseEq : ∀ u∈(P.layout s).slots, poses P.toNative u a b=poses P.toNative u c d)
    (flags : A.flags s t n bad=A.flags s t m bad) (hs : Predicate.side P bad s t n a b) : Predicate.side P bad s t m c d := by
  subst P; subst M
  constructor
  · intro u hu; rcases reps u hu with ⟨hr,hn⟩; rw [←hr,←hn]; exact hs.1 u hu
  · intro e he
    have hlink := (mem_filter.mp he).1
    have h₁ := poseEq e.xs (mem_union_left _ (mem_image_of_mem _ hlink))
    have h₂ := poseEq e.ys (mem_union_right _ (mem_image_of_mem _ hlink))
    change ¬bad _ _ _ _ (poses _ _ _ _) (poses _ _ _ _)
    rw [←h₁,←h₂]
    let q : Addr A.M := (⟨a%A.M,Nat.mod_lt _ A.Mpos⟩,poses A.P.toNative e.xs a b,poses A.P.toNative e.ys a b)
    have eq := congrArg (fun f : A.Flags s => f ⟨e,he⟩ q) flags
    change decide (bad e (a%A.M%A.P.tagMod s) (rightTag A.M n (a%A.M) (A.P.tagMod t)) n q.2.1 q.2.2) =
      decide (bad e (a%A.M%A.P.tagMod s) (rightTag A.M m (a%A.M) (A.P.tagMod t)) m q.2.1 q.2.2) at eq
    have r₁ := rightTag_eq sum A.Mpos hR; have r₂ := rightTag_eq sum' A.Mpos hR
    conv_rhs at eq => rw [hz,Nat.mod_mod_of_dvd _ hL,r₂]
    rw [Nat.mod_mod_of_dvd _ hL,r₁] at eq
    exact fun hh => hs.2 e he (decide_eq_decide.mp eq |>.mpr hh)

end Atlas
end E66ProfilePhysical
