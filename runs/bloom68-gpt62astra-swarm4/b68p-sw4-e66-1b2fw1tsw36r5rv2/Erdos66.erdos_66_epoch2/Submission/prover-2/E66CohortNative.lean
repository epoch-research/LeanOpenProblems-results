import Submission.APGap
import Submission.E66Site
import Submission.E66CohortClock
import Submission.E66CohortBranch

/-! Immutable physical native data, for the literal `E66Layout.SitePlan`.
`actual` uses both the AP-gap theorem and the signed prime-grid separator.
Neither arithmetic supply, nor any body of compatible width-by-width choices,
is an input to the caller. `of_branch_api` is the alternate finite interface. -/
set_option autoImplicit false
noncomputable section
namespace E66Cohort
open E66SlopeIDs E66DynamicSigns E66Layout Filter Finset

/-- Realization of the only analytic supply interface, via f24 at the actual
reduced class. APGap's constant is *not* assumed uniform in the stage. -/
theorem gapAPI : GapAPI := by
  intro M u hM hu
  let : NeZero M := ⟨hM.ne'⟩
  exact Gap.of_real (APGap.exists_prime_in_mul_interval M (u:ZMod M) ((ZMod.isUnit_iff_coprime ..).mpr hu))

def of_branch_api (branch : BranchAPI) (q : Requests := {}) : Factory q :=
  Factory.of_supplies branch gapAPI q

/-- The unconditional infinite factory. `q` specifies optional numerical
requests, not hypotheses; `{}` gives the fixed default construction. -/
def actual (q : Requests := {}) : Factory q := of_branch_api branchAPI q

/-- Permanent physical sign identifier; no era, tag or permutation rank. -/
def row (e : Link) := rowCode e.bits.log2 e.xi e.yi

namespace Factory
variable {q : Requests} (F : Factory q)

/-- A total lookup, including arbitrary links outside all snapshots. The mods
are proved to be identities for every actual calendar row and tag. -/
def ix (b c t : ℕ) : (F.spec b).Id :=
  (⟨c % (F.spec b).R,Nat.mod_lt _ (F.spec b).R_pos⟩,⟨t % (F.spec b).Q,Nat.mod_lt _ (F.spec b).Q_pos⟩)

def den (b c t : ℕ) := grid (F.cohort b).B (F.spec b).Q (F.ix b c t)
def denom (e : Link) (t : ℕ) := F.den e.bits (row e) t
abbrev palette (b : ℕ) := (F.cohort b).palette b
def colors (b : ℕ) := (F.palette b).k
/-- Normalization is **inside** this local function. The integer passed by
`SitePlan.obsAt` is the original native datum, never a pre-normalized field lift. -/
def colAt (b c t x : ℕ) : ℕ := ((F.palette b).col ((x:ZMod (F.prime b)) / (F.den b c t : ZMod (F.prime b)))).val
def color (e : Link) (t x : ℕ) := F.colAt e.bits (row e) t x

def native : Native := ⟨F.guard,F.prime,fun b => (F.spec b).h_pos,fun b => (F.primeFact b).out⟩

/-- The host owner supplies ONLY its non-native choices. The natural tag precision
is the outer clock of THIS factory, sampled at the snapshot's physical round. -/
def sitePlan (era roundOf : ℕ → ℕ) (layout : ℕ → Layout) (active : ℕ → Finset Link)
    (extra : ℕ → Finset Slot) (chance : ℕ → ℕ → unitInterval) : SitePlan where
  toNative := F.native
  era := era
  layout := layout
  tagMod t := 2^(F.tag (roundOf t))
  active := active
  extra := extra
  chance := chance
  denom := F.denom
  color := F.color

theorem row_lt {n : ℕ} {e : Link} (hb : F.Seen n e.bits) (hx : e.xi < 4*2^(F.level n))
    (hy : e.yi < 4*2^(F.level n)) : row e < (F.spec e.bits).R :=
  rowCode_lt (hx.trans_le (F.slots_le hb)) (hy.trans_le (F.slots_le hb))

theorem den_exact {b c t : ℕ} (hc : c < (F.spec b).R) (ht : t < (F.spec b).Q) :
    F.den b c t = (F.cohort b).B + (F.spec b).Q*c + t := by
  simp [den,ix,grid,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt ht]

theorem sign_exact {b c t : ℕ} (hc : c < (F.spec b).R) (ht : t < (F.spec b).Q) :
    legendreSym (F.prime b) (F.den b c t) = sign (F.tape (c,t)) := by
  have h := ((F.cohort b).signs b).2 (F.ix b c t)
  simpa only [den,prime,gridSigns,ix,Nat.mod_eq_of_lt hc,Nat.mod_eq_of_lt ht] using h

theorem prime_four (b : ℕ) : F.prime b % 4 = 3 := ((F.cohort b).signs b).1

theorem den_ne (b c t : ℕ) : (F.den b c t : ZMod (F.prime b)) ≠ 0 := ((F.cohort b).nonzero b).1 _
theorem sum_ne (b c t c' t' : ℕ) : (F.den b c t : ZMod (F.prime b)) + F.den b c' t' ≠ 0 :=
  ((F.cohort b).nonzero b).2 _ _

theorem color_lt (e : Link) (t x : ℕ) : F.color e t x < F.colors e.bits := Fin.isLt _
theorem colors_pow (b : ℕ) : F.colors b ^ q.exponent (F.birthTag b) ≤ (F.prime b)^2 := (F.cohort b).size b

theorem fiber_le (b c t c' t' : ℕ) (X Y : ZMod (F.prime b)) :
    (E66Parabola.fiber (F.den b c t : ZMod (F.prime b)) (F.den b c' t') X Y).card ≤ 2 := by
  apply E66Parabola.fiber_card_le_two _ (F.den_ne b c t) (F.den_ne b c' t') (F.sum_ne b c t c' t')
  rw [ZMod.ringChar_zmod_n]; have := F.prime_four b; omega

/-- Actual function read at this endpoint of the row, on the original LEFT root
x (on the right, read the lift of its actual companion). -/
def seeRoot (side : Bool) (b c t c' t' : ℕ) (X x : ZMod (F.prime b)) :=
  if side then F.colAt b c' t' (X-x).val else F.colAt b c t x.val

def GoodRow (side : Bool) (b c t c' t' : ℕ) (X Y : ZMod (F.prime b)) : Prop :=
  Set.InjOn (F.seeRoot side b c t c' t' X) (E66Parabola.fiber (F.den b c t : ZMod (F.prime b)) (F.den b c' t') X Y : Set _)

/-- Bridges the f63 arithmetic predicate to injectivity of the *actual nat
colors* on the f41 root fiber, at either endpoint. -/
theorem not_good_iff (side : Bool) (b c t c' t' : ℕ) (X Y : ZMod (F.prime b)) :
    ¬ F.GoodRow side b c t c' t' X Y ↔ Collision side (F.palette b).col (F.den b c t) (F.den b c' t') X Y := by
  classical
  unfold GoodRow Set.InjOn Collision
  push Not
  cases side <;> simp only [seeRoot,colAt,Bool.false_eq_true,↓reduceIte, mem_coe,ZMod.natCast_zmod_val,Fin.val_inj] <;>
    constructor <;> rintro ⟨x,hx,y,hy,h₁,h₂⟩ <;> exact ⟨x,hx,y,hy,h₂,h₁⟩

/-- Finite cell of *actual tag lookups*. Neither slope row is required to be the
same as its partner. The two failing subsets can differ. A repeated pair of
lookups is not counted several times: injectivity of either lookup suffices. -/
theorem bad_tags {ι : Type*} (side : Bool) (b c c' : ℕ) (I : Finset ι) (l r : ι → ℕ)
    (fits : ∀ i ∈ I, l i < (F.spec b).Q ∧ r i < (F.spec b).Q)
    (distinct : Set.InjOn l I ∨ Set.InjOn r I) (h X Y : ZMod (F.prime b))
    (sum : ∀ i ∈ I, (F.den b c (l i) : ZMod (F.prime b)) + F.den b c' (r i) = h) :
    (by classical exact (I.filter (fun i => ¬ F.GoodRow side b c (l i) c' (r i) X Y)).card) ≤
      2*((2*q.exponent (F.birthTag b)).sqrt+1)-1 := by
  classical
  let v := F.spec b
  let z (i : ι) : v.Flat × v.Flat := (v.flatten (F.ix b c (l i)),v.flatten (F.ix b c' (r i)))
  apply le_trans _ ((F.palette b).bad side h X Y)
  apply card_le_card_of_injOn z
  · intro i hi
    simp only [mem_coe,mem_filter,mem_univ,true_and,z,v,Spec.A_flat] at hi ⊢
    exact ⟨sum i hi.1,(F.not_good_iff side ..).mp hi.2⟩
  · intro i hi j hj he
    have hi' := (mem_filter.mp hi).1; have hj' := (mem_filter.mp hj).1
    rcases distinct with hl|hr
    · apply hl hi' hj'; have hx := congrArg (fun z : v.Id => z.2.val) (v.flatten.injective (congrArg Prod.fst he))
      simpa only [ix,Nat.mod_eq_of_lt (fits i hi').1,Nat.mod_eq_of_lt (fits j hj').1] using hx
    · apply hr hi' hj'; have hx := congrArg (fun z : v.Id => z.2.val) (v.flatten.injective (congrArg Prod.snd he))
      simpa only [ix,Nat.mod_eq_of_lt (fits i hi').2,Nat.mod_eq_of_lt (fits j hj').2] using hx

end Factory
end E66Cohort
