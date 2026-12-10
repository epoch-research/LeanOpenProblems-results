import Submission.E66ProfileSplice
import Submission.E66ChartHeader
import Submission.E66CohortUse

/-! Target transport for the actual immutable cohort colors and paired root
rows. A root is never included in a target code. -/
set_option autoImplicit false
noncomputable section
namespace E66ProfilePhysical
open E66Cohort E66Layout E66CarryProduct E66PrimeChart Finset
open scoped Classical


def native (P : Native) (u : Slot) : E66ChartHeader.Native :=
  ⟨⟨2^u.start,u.radix,u.radix_pos⟩,P.guard u.bits,P.prime u.bits,P.guard_pos _,(P.isPrime _).pos⟩

def slotTarget (P : Native) (u : Slot) (n : ℕ) : SlotTarget 1 :=
  ⟨u.radix,P.guard u.bits,u.value n,fun _ => u.radix⟩

def wrapper (P : Native) (u : Slot) (a b : ℕ) : Wrapper :=
  ⟨P.rep u a,P.rep u b,P.pad u a,P.pad u b,(trueBit a b u.start).val⟩

def poses (P : Native) (u : Slot) (a b : ℕ) : Pose :=
  (trueBit a b u.stop,⟨(P.pad u a+P.pad u b+(trueBit a b u.start).val)/P.guard u.bits,
    E66ChartDigits.bit_carry (Nat.mod_lt _ (P.guard_pos _)) (Nat.mod_lt _ (P.guard_pos _)) (by have := (trueBit a b u.start).isLt; omega)⟩)

def repack (P : Native) (u : Slot) (a x : ℕ) :=
  E66ChartDigits.pack (P.guard u.bits) (P.prime u.bits) (P.rep u a) x (P.pad u a)

theorem repack_self (P : Native) (u : Slot) (a : ℕ) : repack P u a (P.dat u a) = u.value a :=
  E66ChartDigits.pack_digits ..

structure Step (P : Native) (u : Slot) (m a b v w : ℕ) : Prop where
  fit : v < u.radix ∧ w < u.radix
  bal : v+w+(trueBit a b u.start).val=u.value m+u.radix*(trueBit a b u.stop).val
  pad : E66Slot.pad (P.guard u.bits) v=P.pad u a ∧ E66Slot.pad (P.guard u.bits) w=P.pad u b
  rep : E66Slot.coarse (P.guard u.bits) (P.prime u.bits) v=P.rep u a ∧ E66Slot.coarse (P.guard u.bits) (P.prime u.bits) w=P.rep u b

theorem repack_key (P : Native) (u : Slot) (a : ℕ) {x : ℕ} (hx : x<P.prime u.bits) :
    E66Slot.key (P.guard u.bits) (P.prime u.bits) (repack P u a x)=(P.rep u a,P.pad u a,x) := by
  have eq : repack P u a x = E66Slot.pack (P.guard u.bits) (P.prime u.bits) (P.rep u a) (P.pad u a) x := by
    unfold repack E66ChartDigits.pack E66Slot.pack; ring
  rw [eq]; exact E66Slot.key_pack (Nat.mod_lt _ (P.guard_pos _)) hx _

abbrev datum (P : Native) (u : Slot) (a : ℕ) : ZMod (P.prime u.bits) := (P.dat u a : ℕ)

theorem datum_val (P : Native) (u : Slot) (a : ℕ) : (datum P u a).val = P.dat u a :=
  (ZMod.val_natCast ..).trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (P.isPrime _).pos))

theorem physical_ordinary (P : Native) (u : Slot) {a b n : ℕ} (hab : a+b=n) :
    ordinary (slotTarget P u n) (poses P u a b) (wrapper P u a b) (datum P u a) (datum P u b) := by
  change repack P u a _ + repack P u b _ + _ = _
  rw [datum_val,datum_val,repack_self,repack_self]; exact slot_sum hab u

/-- Transfer exactly the two ordinary sums on this slot; the comparison to
W itself checks a partial final repeat. -/
theorem slot_step (P : Native) (u : Slot) {a b n m : ℕ} (hab : a+b=n)
    (x y : ZMod (P.prime u.bits)) [NeZero (P.prime u.bits)]
    (head : (native P u).read n (poses P u a b).1=(native P u).read m (poses P u a b).1)
    (hs : x+y=(slotTarget P u m).target _ (poses P u a b))
    (hg : (slotTarget P u n).see (poses P u a b) (datum P u a) (datum P u b) =
      (slotTarget P u m).see (poses P u a b) x y) :
    Step P u m a b (repack P u a x.val) (repack P u b y.val) := by
  let z := poses P u a b
  let w := wrapper P u a b
  have hh : E66ChartDigits.header (P.guard u.bits) (P.prime u.bits) ((slotTarget P u n).total z) =
      E66ChartDigits.header (P.guard u.bits) (P.prime u.bits) ((slotTarget P u m).total z) :=
    congrArg (fun q : E66ChartHeader.Wrapper (native P u) => (q.1.val,q.2.val)) head
  have hw := ((ordinary_iff (slotTarget P u n) z w _ _ (P.guard_pos u.bits) rfl).mp (physical_ordinary P u hab)).2
  have hbal := (ordinary_iff (slotTarget P u m) z w x y (P.guard_pos _) rfl).mpr ⟨hs,by
    change passed _ (E66ChartDigits.header (P.guard u.bits) _ _) _ _ at hw
    rw [hh] at hw
    exact hg ▸ hw⟩
  have cmp (l : ℕ) (v v' : ZMod (P.prime u.bits)) (he : compare v.val (u.radix/P.guard u.bits%P.prime u.bits)=compare v'.val (u.radix/P.guard u.bits%P.prime u.bits)) (h₁ : v.val=P.dat u l) : repack P u l v'.val < u.radix := by
    apply Nat.compare_eq_lt.mp
    have h₀ : compare (repack P u l v.val) u.radix = .lt := Nat.compare_eq_lt.mpr (by rw [h₁,repack_self]; exact u.value_lt _)
    have hpad : P.pad u l < P.guard u.bits := Nat.mod_lt _ (P.guard_pos _)
    unfold repack at h₀ ⊢
    rw [E66ChartDigits.compare_cut hpad v.val_lt,he] at h₀
    rwa [E66ChartDigits.compare_cut hpad v'.val_lt]
  have hka := repack_key P u a x.val_lt; have hkb := repack_key P u b y.val_lt
  exact ⟨⟨cmp a _ x (congrArg (fun w => w.2.2.1 0) hg) (datum_val ..),
           cmp b _ y (congrArg (fun w => w.2.2.2 0) hg) (datum_val ..)⟩, hbal,
    ⟨congrArg (fun w => w.2.1) hka,congrArg (fun w => w.2.1) hkb⟩,
    ⟨congrArg Prod.fst hka,congrArg Prod.fst hkb⟩⟩

variable {req : Requests} (F : Factory req) (z : Policy)


def rightTag (M n i t : ℕ) := E66Slot.reflectDigit M n i % t

theorem rightTag_eq {a b n M t : ℕ} (hab : a+b=n) (hM : 0<M) (ht : t∣M) :
    rightTag M n (a%M) t = b%t := by
  have h : E66Slot.reflectDigit M n (a%M) = b%M := by
    simpa only [E66Slot.reflectDigit,Nat.mod_mod] using
      ((E66Slot.mod_eq_reflectDigit_iff hM).mpr (show b+a ≡ n [MOD M] by rw [Nat.add_comm,hab])).symm
  rw [rightTag,h,Nat.mod_mod_of_dvd _ ht]

def frame (s t M n : ℕ) (e : Link) : Frame (F.prime e.bits) M (F.colors e.bits) (F.colors e.bits) 1 where
  xs := slotTarget F.native e.xs n
  ys := slotTarget F.native e.ys n
  left i := F.denom e (i.val%(F.physical z).tagMod s)
  right i := F.denom e (rightTag M n i.val ((F.physical z).tagMod t))
  colL i x := ⟨F.color e (i.val%(F.physical z).tagMod s) x.val,F.color_lt ..⟩
  colR i x := ⟨F.color e (rightTag M n i.val ((F.physical z).tagMod t)) x.val,F.color_lt ..⟩

def localRow (s t M n : ℕ) (e : Link) (q : Addr M) : Fin 2 → Option (Glyph (F.colors e.bits) (F.colors e.bits) 1) :=
  E66ProfileCode.row ((frame F z s t M n e).roots q) ((frame F z s t M n e).glyph q)

theorem frame_small (s t M n : ℕ) (e : Link) (q : Addr M) : ((frame F z s t M n e).roots q).card ≤ 2 := F.fiber_le ..

/-- Test at an inactive link in the literal natural gate. -/
theorem unshifted {τ : Shift} {s : ℕ} {e : Link} {j i x y : ℕ} (hin : e∉(F.physical z).active s) :
    (F.physical z).curve τ s j i e x y ↔ (y : ZMod (F.prime e.bits)) = x^2/(F.denom e i : ZMod (F.prime e.bits)) := by
  change (F.denom e i * y ≡ x^2 + F.denom e i * (F.physical z).offset τ s j i e [MOD F.prime e.bits]) ↔ _
  rw [SitePlan.offset,if_neg hin,Nat.mul_zero,Nat.add_zero,←ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_pow,
    eq_div_iff (show (F.denom e i : ZMod (F.prime e.bits)) ≠ 0 from F.den_ne e.bits (row e) i),mul_comm]

structure ColoredStep (P : SitePlan) (e : Link) (τ : Shift) (s t i j m a b vx wx vy wy : ℕ) : Prop where
  xs : Step P.toNative e.xs m a b vx wx
  ys : Step P.toNative e.ys m a b vy wy
  old : ∀ J, P.curve τ s J i e (E66Slot.data (P.guard e.bits) (P.prime e.bits) vx) (E66Slot.data (P.guard e.bits) (P.prime e.bits) vy)
  new : ∀ K, P.curve τ t K j e (E66Slot.data (P.guard e.bits) (P.prime e.bits) wx) (E66Slot.data (P.guard e.bits) (P.prime e.bits) wy)
  colL : P.color e i (E66Slot.data (P.guard e.bits) (P.prime e.bits) vx) = P.color e i (P.dat e.xs a)
  colR : P.color e j (E66Slot.data (P.guard e.bits) (P.prime e.bits) wx) = P.color e j (P.dat e.xs b)

/-- A real site at one target supplies an occupied ordinal. Reading that
same ordinal at an equal code produces a single compatible pair of slot
moves, including actual unshifted gates and the two literal nat colors. -/
theorem lift_link {τ : Shift} {s t M n m a b : ℕ} (e : Link)
    (hM : 0<M) (hl : (F.physical z).tagMod s ∣ M) (hr : (F.physical z).tagMod t ∣ M)
    (hab : a+b=n) (htarget : n%M=m%M)
    (hL : e∉(F.physical z).active s) (hR : e∉(F.physical z).active t)
    (passL : (F.physical z).curve τ s ((F.physical z).idx s a) ((F.physical z).tag s a) e
      (F.native.dat e.xs a) (F.native.dat e.ys a))
    (passR : (F.physical z).curve τ t ((F.physical z).idx t b) ((F.physical z).tag t b) e
      (F.native.dat e.xs b) (F.native.dat e.ys b))
    (heads : ∀ u ∈ ({e.xs,e.ys} : Finset Slot), ∀ c, (native F.native u).read n c = (native F.native u).read m c)
    (rows : ∀ q,localRow F z s t M n e q=localRow F z s t M m e q) :
    ∃ vx wx vy wy, ColoredStep (F.physical z) e τ s t ((F.physical z).tag s a) ((F.physical z).tag t b) m a b vx wx vy wy := by
  let P := F.physical z
  let l := P.tag s a
  let r := P.tag t b
  let Z : Fin M := ⟨a%M,Nat.mod_lt _ hM⟩
  have ltag : Z.val%P.tagMod s=l := Nat.mod_mod_of_dvd _ hl
  have rtag : rightTag M n Z.val (P.tagMod t)=r := rightTag_eq hab hM hr
  have rtag' : rightTag M m Z.val (P.tagMod t)=r := by simpa only [rightTag,←htarget,E66Slot.reflectDigit] using rtag
  let f := frame F z s t M n e; let g := frame F z s t M m e
  let q : Addr M := (Z,poses F.native e.xs a b,poses F.native e.ys a b)
  let x : ZMod (F.prime e.bits) := datum F.native e.xs a; let x' : ZMod (F.prime e.bits) := datum F.native e.xs b
  let y : ZMod (F.prime e.bits) := datum F.native e.ys a; let y' : ZMod (F.prime e.bits) := datum F.native e.ys b
  have htl : f.left Z=(F.denom e l : ZMod (F.prime e.bits)) := congrArg (fun i => (F.denom e i : ZMod (F.prime e.bits))) ltag
  have htr : f.right Z=(F.denom e r : ZMod (F.prime e.bits)) := congrArg (fun i => (F.denom e i : ZMod (F.prime e.bits))) rtag
  have htr' : g.right Z=(F.denom e r : ZMod (F.prime e.bits)) := congrArg (fun i => (F.denom e i : ZMod (F.prime e.bits))) rtag'
  have hy : y=x^2/f.left Z := by rw [htl]; exact (unshifted F z hL).mp passL
  have hy' : y'=x'^2/f.right Z := by rw [htr]; exact (unshifted F z hR).mp passR
  obtain ⟨hroot,hx',_,_,_,_⟩ := (f.physical_pair_iff q (wrapper F.native e.xs a b) (wrapper F.native e.ys a b) x y x' y'
    (F.native.guard_pos _) (F.native.guard_pos _) rfl rfl).mp ⟨hy,hy',physical_ordinary _ _ hab,physical_ordinary _ _ hab⟩
  obtain ⟨idx,hidx⟩ := (E66ProfileCode.row_spec _ (f.glyph q) (frame_small F z s t M n e q) _).mpr ⟨x,hroot,rfl⟩
  change localRow F z s t M n e q idx=_ at hidx
  rw [rows q] at hidx
  obtain ⟨X,hX,hg⟩ := (E66ProfileCode.row_spec _ (g.glyph q) (frame_small F z s t M m e q) _).mp ⟨idx,hidx⟩
  let X' := g.xs.target _ q.2.1-X
  let Y := X^2/g.left Z; let Y' := X'^2/g.right Z
  have addX : X+X'=g.xs.target _ q.2.1 := by dsimp [X']; abel
  have addY : Y+Y'=g.ys.target _ q.2.2 := E66Parabola.mem_fiber.mp hX
  have ex : f.xs.see q.2.1 x x'=g.xs.see q.2.1 X X' := by
    simpa only [Frame.glyph,←hx'] using congrArg (fun o => o.2.1) hg.symm
  have ey : f.ys.see q.2.2 y y'=g.ys.see q.2.2 Y Y' := by
    rw [hy,hy']; simpa only [Frame.glyph,←hx'] using congrArg (fun o => o.2.2) hg.symm
  let : NeZero (F.native.prime e.xs.bits) := ⟨(F.primeFact e.bits).out.ne_zero⟩
  let : NeZero (F.native.prime e.ys.bits) := ⟨(F.primeFact e.bits).out.ne_zero⟩
  have sx := slot_step F.native e.xs hab X X' (heads _ (by simp) _) addX ex
  have sy := slot_step F.native e.ys hab Y Y' (heads _ (by simp) _) addY ey
  have keyD (u : Slot) (v : ℕ) (X : ZMod (F.prime u.bits)) :
      E66Slot.data (F.guard u.bits) (F.prime u.bits) (repack F.native u v X.val)=X.val :=
    congrArg (fun q => q.2.2) (repack_key F.native u v X.val_lt)
  refine ⟨_,_,_,_,sx,sy,?_,?_,?_,?_⟩
  · intro J; apply (unshifted F z hL).mpr
    change (_ : ZMod (F.prime e.bits)) = _^2 / (F.denom e l : ZMod (F.prime e.bits))
    erw [keyD e.ys a Y,keyD e.xs a X,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,←htl]; rfl
  · intro K; apply (unshifted F z hR).mpr
    change (_ : ZMod (F.prime e.bits)) = _^2 / (F.denom e r : ZMod (F.prime e.bits))
    erw [keyD e.ys b Y',keyD e.xs b X',ZMod.natCast_zmod_val,ZMod.natCast_zmod_val,←htr']
  · have hc := congrArg (fun o => o.1.1.val) hg
    change F.color e (Z.val%P.tagMod s) X.val=F.color e (Z.val%P.tagMod s) x.val at hc
    rw [ltag,show x.val=F.native.dat e.xs a from datum_val ..] at hc
    change F.color e l _=F.color e l _; erw [keyD e.xs a X]; exact hc
  · have hc := congrArg (fun o => o.1.2.val) hg
    change F.color e (rightTag M m Z.val (P.tagMod t)) X'.val=F.color e (rightTag M n Z.val (P.tagMod t)) (f.xs.target _ q.2.1-x).val at hc
    rw [rtag',rtag,←hx',show x'.val=F.native.dat e.xs b from datum_val ..] at hc
    change F.color e r _=F.color e r _; erw [keyD e.xs b X']; exact hc

end E66ProfilePhysical
