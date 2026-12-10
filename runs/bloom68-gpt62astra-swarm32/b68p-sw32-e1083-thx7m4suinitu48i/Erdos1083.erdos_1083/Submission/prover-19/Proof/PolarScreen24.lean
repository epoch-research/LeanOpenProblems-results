import Submission.Proof.PolarSchedule

/-! # Numerical proper-trace screening for positive split orders

For two positive orders the only screened query on a side has support dimension
`s` and proper trace dimension `s-1`; that query must come from a null opposite
carrier. With a positive red order and bare blue points, one never screens a
blue query on the red side. On the blue side the two exceptional possibilities
are precisely the `j=s` full-height divisor and `h=s, j=s-1` secondary divisor.
The case of bare red is the mirror image. The budgets and dimensions determine
the cut exponents before any finite edge graph. Geometric pricing of the two
exceptional kinds, and the proper/full checks, are separate inputs.
-/
namespace Polar24.SplitScreen

inductive Mode | both | positiveBare | barePositive deriving DecidableEq

def Mode.rev : Mode → Mode
  | .both => .both
  | .positiveBare => .barePositive
  | .barePositive => .positiveBare

@[simp] theorem Mode.rev_rev (m : Mode) : m.rev.rev = m := by cases m <;> rfl

/-- `a=d-e,b=d-f`. In the one-positive-order cases only the indicated ambient
support bound matters, not the rank/format of any other coordinates. -/
inductive Shape (a b h j : ℕ) : Mode → Prop
  | both : Shape a b h j .both
  | positiveBare (order : a < b) (ambient : h ≤ a+b) : Shape a b h j .positiveBare
  | barePositive (order : b < a) (ambient : j ≤ a+b) : Shape a b h j .barePositive

def mode (e f : ℕ) : Mode := if e=0 then .barePositive else if f=0 then .positiveBare else .both

theorem shape_of_orders {d e f h j : ℕ} (he : e ≤ d) (hf : f ≤ d) (hp : 0 < e+f)
    (hh : h ≤ 2*d-e) (hj : j ≤ 2*d-f) : Shape (d-e) (d-f) h j (mode e f) := by
  unfold mode
  split_ifs with hz hfz
  · exact .barePositive (by omega) (by omega)
  · exact .positiveBare (by omega) (by omega)
  · exact .both

/-- Maximal surviving trace on this coordinate support, before clipping by its
properness and by the actual opposite carrier's maximal test dimension. -/
def cutoff (m : Mode) (s h j : ℕ) : ℕ :=
  match m with
  | .both => if h=s then s-2 else s-1
  | .positiveBare => s-1
  | .barePositive => if h=s then s-2 else if h=s-1 ∧ j=s then s-3 else s-1

/-- For the X shore `bit` is the *blue* marker's type: zero for null and one for
nonnull. For the Y shore use `m.rev`, swap `h,j`, and use the red bit. -/
def cap (m : Mode) (s h j bit : ℕ) : ℕ := min (h-1) (min (s-1-bit) (cutoff m s h j))

theorem cap_lt (m : Mode) {h : ℕ} (hh : 0 < h) (s j bit : ℕ) : cap m s h j bit < h :=
  (Nat.min_le_left ..).trans_lt (by omega)

/-- Thus the dimension slot in a scheduled whole-fiber dependence hypothesis is
literally the screen cap, not a further truncated expression. -/
@[simp] theorem sub_width (m : Mode) (s h j bit : ℕ) :
    h - (h - cap m s h j bit) = cap m s h j bit :=
  Nat.sub_sub_self ((Nat.min_le_left ..).trans (Nat.sub_le ..))

private theorem cap_bound (m : Mode) (s h j t : ℕ) : cap m s h j t ≤ s-1 :=
  (Nat.min_le_right ..).trans ((Nat.min_le_left ..).trans (Nat.sub_le ..))

private theorem cap_cutoff (m : Mode) (s h j t : ℕ) : cap m s h j t ≤ cutoff m s h j :=
  (Nat.min_le_right ..).trans (Nat.min_le_right ..)

/-- In integer ratios, `h/(h-x) > s-1` can only occur at codimension one. -/
private theorem safe_slope {h x s : ℕ} (hS : 3 ≤ s) (hx : x<h) (hB : x ≤ s-1)
    (hif : h=s → x ≤ s-2) : h ≤ (s-1)*(h-x) := by
  let n := h-x
  have hn : 0 < n := Nat.sub_pos_of_lt hx
  have eq : n+x=h := Nat.sub_add_cancel hx.le
  by_cases hn' : n=1
  · change h ≤ (s-1)*n
    rw [hn',Nat.mul_one]
    by_contra hc
    have ht : h=s := by omega
    have := hif ht; omega
  · have H : (s-2)*2 ≤ (s-2)*n := Nat.mul_le_mul_left _ (by omega)
    have hnat : s-1=(s-2)+1 := by omega
    rw [hnat,Nat.add_mul,Nat.one_mul]
    change h ≤ (s-2)*n+n
    omega

private theorem safe_slope' {h x s : ℕ} (hS : 5 ≤ s) (hx : x<h) (hB : x ≤ s-1)
    (hif : h=s → x ≤ s-2) (hif' : h=s-1 → x ≤ s-3) : h ≤ (s-2)*(h-x) := by
  let n := h-x
  have hn : 0 < n := Nat.sub_pos_of_lt hx
  have eq : n+x=h := Nat.sub_add_cancel hx.le
  by_cases hn' : n=1
  · change h ≤ (s-2)*n
    rw [hn',Nat.mul_one]
    by_contra hc
    by_cases ht : h=s
    · have := hif ht; omega
    · have ht' : h=s-1 := by omega
      have := hif' ht';omega
  · have H : (s-3)*2 ≤ (s-3)*n := Nat.mul_le_mul_left _ (by omega)
    have hnat : s-2=(s-3)+1 := by omega
    rw [hnat,Nat.add_mul,Nat.one_mul]
    change h ≤ (s-3)*n+n
    omega

private theorem cap_at_critical {m : Mode} (hm : m ≠ .positiveBare) (s j bit : ℕ) :
    cap m s s j bit ≤ s-2 := by
  apply (cap_cutoff ..).trans
  cases m <;> simp_all [cutoff]

private theorem cap_at_secondary (s bit : ℕ) (hs : 0 < s) :
    cap .barePositive s (s-1) s bit ≤ s-3 := by
  apply (cap_cutoff ..).trans
  simp [cutoff,show s-1≠s by omega]

private theorem left_reg {a b h j bitX bitY : ℕ} (ha : 2 ≤ a) (ab : a < b)
    (hh : 0<h) (hj : 0<j) (hx : h ≤ a+b) :
    Regime a b h j (h-cap .positiveBare (a+b) h j bitY) (j-cap .barePositive (a+b) j h bitX) := by
  let s := a+b
  let x := cap .positiveBare s h j bitY
  let y := cap .barePositive s j h bitX
  have hs : 5≤ s := by dsimp [s];omega
  have hx' : x<h := cap_lt _ hh _ _ _
  have hy' : y<j := cap_lt _ hj _ _ _
  have y₀ : j=s → y ≤ s-2 := by
    intro e; dsimp only [y]; rw [e]; exact cap_at_critical (m:=.barePositive) (by decide) _ _ _
  by_cases H : h=s
  · apply Regime.criticalLeft _ _ ab.le
    · exact hx.trans (Nat.le_mul_of_pos_right _ (Nat.sub_pos_of_lt hx'))
    · exact safe_slope' hs hy' (cap_bound ..) y₀ (by
        intro e; subst h j; exact cap_at_secondary _ _ (by omega))
  · exact .balanced (safe_slope (by omega : 3≤ s) hx' (cap_bound ..) (fun e => (H e).elim))
      (safe_slope (by omega : 3≤ s) hy' (cap_bound ..) y₀)

/-- Surviving finite trace dimensions are exactly the `h-cx,j-cy` inputs to the
true two-pass forest cutter. The low endpoint case needs no exceptional callback. -/
theorem regime {a b h j : ℕ} {m : Mode} (sh : Shape a b h j m) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hh : 0<h) (hj : 0<j) (bitX bitY : ℕ) :
    Regime a b h j (h-cap m (a+b) h j bitY) (j-cap m.rev (a+b) j h bitX) := by
  cases sh with
  | both =>
    apply Regime.balanced <;> apply safe_slope (by omega) (cap_lt _ (by omega) _ _ _) (cap_bound ..) <;>
      intro H <;> rw [H] <;> apply cap_at_critical <;> decide
  | positiveBare ab hx => exact left_reg ha ab hh hj hx
  | barePositive ba hy' =>
    have H := left_reg (bitX:=bitY) (bitY:=bitX) hb ba hj hh (by simpa only [add_comm b a] using hy')
    generalize hx : j-cap .positiveBare (b+a) j h bitX = Y at H
    generalize hy : h-cap .barePositive (b+a) h j bitY = X at H
    rw [add_comm b a] at hx hy
    change Regime a b h j (h-cap .barePositive (a+b) h j bitY) (j-cap .positiveBare (a+b) j h bitX)
    rw [hx,hy]
    cases H with
    | balanced hr hl => exact .balanced (by simpa only [add_comm a b] using hl) (by simpa only [add_comm a b] using hr)
    | criticalRight hr hl ba => exact .criticalLeft (by simpa only [add_comm a b] using hl) (by simpa only [add_comm a b] using hr) ba
    | criticalLeft hr hl ba => exact .criticalRight (by simpa only [add_comm a b] using hl) (by simpa only [add_comm a b] using hr) ba
    | oneRed ho hr => exact .oneBlue ho (by simpa only [add_comm a b] using hr)
    | oneBlue ho hr => exact .oneRed ho (by simpa only [add_comm a b] using hr)

/-- Exactly the ordinary cut invocation after screening (for strictly positive dimensions). -/
noncomputable def schedule {a b h j : ℕ} {m : Mode} (sh : Shape a b h j m)
    (ha : 2 ≤ a) (hb : 2 ≤ b) (hh : 0<h) (hj : 0<j) (bitX bitY : ℕ) :
    Schedule a b h j (h-cap m (a+b) h j bitY) (j-cap m.rev (a+b) j h bitX) :=
  Classical.choice (schedule_of_regime (by omega) (by omega) (Nat.sub_pos_of_lt (cap_lt _ hh _ _ _))
    (Nat.sub_pos_of_lt (cap_lt _ hj _ _ _)) (Nat.sub_le ..) (Nat.sub_le ..) (regime sh ha hb hh hj bitX bitY))

/-- Classification of a discarded query site. Dimensions are natural, so a proper
trace on a nonempty positive-dimensional support is `t < h`; null gives `bit=0`. -/
def Exceptional (m : Mode) (s h j bit t : ℕ) : Prop :=
  match m with
  | .both => h=s ∧ t=s-1 ∧ bit=0
  | .positiveBare => False
  | .barePositive => (h=s ∧ t=s-1 ∧ bit=0) ∨ (j=s ∧ h=s-1 ∧ t=s-2)

theorem exceptional_of_high {m : Mode} {s h j bit t : ℕ} (hp : t<h) (ht : t+bit ≤ s-1)
    (hc : cap m s h j bit < t) : Exceptional m s h j bit t := by
  unfold cap at hc
  have hcut := cap_cutoff m s h j bit
  cases m <;> simp only [Exceptional,cutoff] at *
  · split_ifs at hc <;> omega
  · omega
  · split_ifs at hc with e ej
    · left; omega
    · right; omega
    · omega

/-- On proper traces satisfying the absolute bound (in Nat-subtraction form),
these saturated numerical cases are *exactly* the cases our screen discards.
This is not a classification or a price for the underlying geometric carriers. -/
theorem high_iff_exceptional {m : Mode} {s h j bit t : ℕ} (hs : 3 ≤ s)
    (hp : t < h) (ht : t ≤ s-1-bit) : cap m s h j bit < t ↔ Exceptional m s h j bit t := by
  constructor
  · intro hc; exact exceptional_of_high hp (by omega) hc
  · intro H
    have hcut := cap_cutoff m s h j bit
    cases m with
    | both => obtain ⟨rfl,rfl,_⟩ := H; simp [cutoff] at hcut; omega
    | positiveBare => exact H.elim
    | barePositive =>
      rcases H with ⟨rfl,rfl,_⟩ | ⟨rfl,rfl,rfl⟩
      · simp [cutoff] at hcut; omega
      · simp [cutoff, show j-1 ≠ j by omega] at hcut; omega

end Polar24.SplitScreen
