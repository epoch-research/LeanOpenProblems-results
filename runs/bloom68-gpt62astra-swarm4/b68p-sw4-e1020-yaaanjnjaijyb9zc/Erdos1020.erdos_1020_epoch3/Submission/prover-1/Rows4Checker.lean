import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# An integer weighted-clause inference

Indices `0,...,511` are Boolean variables; literal `2*i` is positive,
`2*i+1` negative. A clause says that at least one of its literals is true.
An inference adds nonnegative multiples of previously established clauses
and of a lower bound on the weighted objective. To refute the falsification
of the conclusion we compute a separate upper bound for each binary variable.
There is no linear solver, rational arithmetic, or SAT oracle in the checker.
-/
namespace Erdos1020.Rows4.PB

abbrev Model := Nat → Bool
def truth (x : Model) (l : Nat) : Bool := x (l/2) == (l%2 == 0)

def fields (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, p => p % b :: fields b n (p / b)

def lits (c : Nat) : List Nat := fields 1024 (c%256) (c/256)
def Satisfies (x : Model) (c : Nat) : Prop := ∃ l ∈ lits c, truth x l = true

theorem fields_lt {b : Nat} (hb : 0 < b) (n p : Nat) : ∀ l ∈ fields b n p, l < b := by
  induction n generalizing p with
  | zero => simp [fields]
  | succ n ih => simpa [fields] using And.intro (Nat.mod_lt p hb) (ih (p/b))

/-- Complete binary trie, low variable bit first. Each leaf has an on and an off score. -/
def V : Nat → Type
  | 0 => Nat × Nat
  | d+1 => V d × V d

def eval : (d : Nat) → V d → Model → Nat
  | 0, v, x => if x 0 then v.1 else v.2
  | d+1, v, x => eval d v.1 (fun k => x (2*k)) + eval d v.2 (fun k => x (2*k+1))

def upper : (d : Nat) → V d → Nat
  | 0, v => max v.1 v.2
  | d+1, v => upper d v.1 + upper d v.2

theorem le_upper (x : Model) : ∀ d v, eval d v x ≤ upper d v := by
  intro d; induction d generalizing x with
  | zero => intro v; simp only [eval,upper]; split <;> simp
  | succ d ih => intro v; exact Nat.add_le_add (ih _ _) (ih _ _)

/-- Modify just one sign of one coefficient. -/
def edit : (d : Nat) → Nat → Bool → (Nat → Nat) → V d → V d
  | 0, _, b, g, v => if b then (g v.1, v.2) else (v.1, g v.2)
  | d+1, i, b, g, v => if i%2 == 0 then (edit d (i/2) b g v.1, v.2)
                         else (v.1, edit d (i/2) b g v.2)

theorem eval_bump (d i : Nat) (hi : i < 2^d) (b : Bool) (w : Nat) (v : V d) (x : Model) :
    eval d (edit d i b (· + w) v) x = eval d v x + (if x i == b then w else 0) := by
  induction d generalizing i x with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i; cases b <;> cases h : x 0 <;> simp [eval, edit, h]
  | succ d ih =>
    simp only [Nat.pow_succ] at hi
    have hh : i / 2 < 2^d := by omega
    by_cases h : i%2 = 0
    · have he : 2*(i/2) = i := by omega
      simp [edit,eval,h,ih _ hh _ _,he,Nat.add_right_comm]
    · have he : 2*(i/2)+1 = i := by omega
      simp [edit,eval,h,ih _ hh _ _,he,Nat.add_assoc]

theorem eval_erase (d i : Nat) (hi : i < 2^d) (b : Bool) (v : V d) (x : Model) (hn : x i ≠ b) :
    eval d (edit d i b (fun _ => 0) v) x = eval d v x := by
  induction d generalizing i x with
  | zero =>
    have : i = 0 := by simpa using hi
    subst i; cases b <;> cases h : x 0 <;> simp_all [eval,edit]
  | succ d ih =>
    simp only [Nat.pow_succ] at hi
    have hh : i / 2 < 2^d := by omega
    by_cases h : i%2 = 0
    · have he : 2*(i/2) = i := by omega
      have hx : (fun k => x (2*k)) (i/2) ≠ b := by simpa [he] using hn
      simp [edit,eval,h,ih _ hh _ (fun k => x (2*k)) hx]
    · have he : 2*(i/2)+1 = i := by omega
      have hx : (fun k => x (2*k+1)) (i/2) ≠ b := by simpa [he] using hn
      simp [edit,eval,h,ih _ hh _ (fun k => x (2*k+1)) hx]

def addLits (ls : List Nat) (w : Nat) (v : V 9) : V 9 :=
  ls.foldl (fun u l => edit 9 (l/2) (l%2 == 0) (· + w) u) v

def eraseLits (ls : List Nat) (v : V 9) : V 9 :=
  ls.foldl (fun u l => edit 9 (l/2) (l%2 == 0) (fun _ => 0) u) v

theorem eval_addLits (ls : List Nat) (ok : ∀ l ∈ ls, l < 1024) (w : Nat) (v : V 9) (x : Model) :
    eval 9 (addLits ls w v) x = eval 9 v x + ((ls.map fun l => if truth x l then w else 0).sum) := by
  induction ls generalizing v with
  | nil => simp [addLits]
  | cons l ls ih =>
    have h : l/2 < 2^9 := by have := ok l (by simp); omega
    simp only [addLits, List.foldl_cons, List.map_cons, List.sum_cons]
    rw [← addLits, ih (fun k hk => ok k (by simp [hk])), eval_bump _ _ h]
    simp [truth,Nat.add_assoc]

theorem eval_addClause {x : Model} {c : Nat} (sat : Satisfies x c) (w : Nat) (v : V 9) :
    eval 9 v x + w ≤ eval 9 (addLits (lits c) w v) x := by
  rw [eval_addLits (lits c) (fields_lt (by decide) _ _)]
  obtain ⟨l,hl,ht⟩ := sat
  have hm : w ∈ (lits c).map (fun l => if truth x l then w else 0) := List.mem_map.mpr ⟨l,hl,by simp [ht]⟩
  exact Nat.add_le_add_left (List.single_le_sum (fun n _ => Nat.zero_le n) _ hm) _

theorem eval_eraseLits (ls : List Nat) (ok : ∀ l ∈ ls, l < 1024)
    (v : V 9) (x : Model) (hn : ∀ l ∈ ls, truth x l = false) :
    eval 9 (eraseLits ls v) x = eval 9 v x := by
  induction ls generalizing v with
  | nil => rfl
  | cons l ls ih =>
    have h : l/2 < 2^9 := by have := ok l (by simp); omega
    have hx : x (l/2) ≠ (l%2 == 0) := by simpa [truth] using hn l (by simp)
    simp only [eraseLits, List.foldl_cons]; rw [← eraseLits, ih (fun k hk => ok k (by simp [hk])) _ (fun k hk => hn k (by simp [hk]))]
    exact eval_erase _ _ h _ _ _ hx

/-- Rows `0..255` are full; rows `256..511` are short. -/
def wt (i : Nat) : Nat := if i<256 then 108 else 67
def mass (x : Model) : Nat := ((List.range 512).map fun i => if x i then wt i else 0).sum

def zeros : (d : Nat) → V d | 0 => (0,0) | d+1 => (zeros d, zeros d)
theorem eval_zeros (d : Nat) (x : Model) : eval d (zeros d) x = 0 := by
  induction d generalizing x <;> simp_all [eval, zeros]

def initSlow (w : Nat) : V 9 := (List.range 512).foldl (fun v i => edit 9 i true (· + w*wt i) v) (zeros 9)
private theorem eval_initSlow (w : Nat) (x : Model) : eval 9 (initSlow w) x = w * mass x := by
  suffices hh : ∀ (li : List Nat) (v : V 9), (∀ i ∈ li, i < 512) →
      eval 9 (li.foldl (fun v i => edit 9 i true (· + w * wt i) v) v) x =
        eval 9 v x + w * (li.map fun i => if x i then wt i else 0).sum by
    simpa [initSlow, mass, eval_zeros] using hh (List.range 512) (zeros 9) (by simp)
  intro li; induction li with
  | nil => simp
  | cons i li ih =>
    intro v ok; have hi : i < 2^9 := ok i (by simp)
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih _ (fun k hk => ok k (by simp [hk])), eval_bump _ _ hi, Nat.mul_add]
    cases x i <;> simp [Nat.add_assoc]

/-- The two weights depend only on the most significant index bit. -/
def times : (d : Nat) → Nat → V d → V d
  | 0, w, v => (v.1*w,v.2*w)
  | d+1, w, v => (times d w v.1,times d w v.2)
theorem eval_times (d w : Nat) (v : V d) (x : Model) : eval d (times d w v) x = w*eval d v x := by
  induction d generalizing x with
  | zero => cases h : x 0 <;> simp [eval,times,Nat.mul_comm,h]
  | succ d ih => simp [eval,times,ih,Nat.mul_add]

def replicatePair (d : Nat) (v : V 1) : V (d+1) := match d with
  | 0 => v
  | k+1 => let t := replicatePair k v; (t,t)

def seed : V 9 := replicatePair 8 ((108,0),(67,0))
set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem seed_eq : seed = initSlow 1 := by rfl

def hids (z : Nat) := z % 65536
def mult (z : Nat) := z / 65536

def applyHints (db : Nat → Nat) (hs : List Nat) (v : V 9) : V 9 :=
  hs.foldl (fun u z => addLits (lits (db (hids z))) (mult z) u) v

theorem eval_applyHints (db : Nat → Nat) (hs : List Nat) (v : V 9) (x : Model)
    (h : ∀ z ∈ hs, Satisfies x (db (hids z))) :
    eval 9 v x + (hs.map mult).sum ≤ eval 9 (applyHints db hs v) x := by
  induction hs generalizing v with
  | nil => simp [applyHints]
  | cons z hs ih =>
    simp only [applyHints, List.foldl_cons, List.map_cons, List.sum_cons]
    rw [← applyHints]; have h1 := eval_addClause (h z (by simp)) (mult z) v
    have h2 := ih (addLits (lits (db (hids z))) (mult z) v) (fun k hk => h k (by simp [hk]))
    omega

/-- All multiplier/index pairs are given as ordinary 48-bit fields. -/
def check (db : Nat → Nat) (idx c d count packed : Nat) : Bool :=
  let hs := fields (2^48) count packed
  hs.all (fun z => hids z < idx) &&
    decide (upper 9 (eraseLits (lits c) (applyHints db hs (times 9 d seed))) <
      (108*256+1)*d + (hs.map mult).sum)

theorem check_sound (db : Nat → Nat) (idx c d count packed : Nat) (ok : check db idx c d count packed = true)
    (x : Model) (big : 108*256 < mass x) (prior : ∀ j < idx, Satisfies x (db j)) : Satisfies x c := by
  let hs := fields (2^48) count packed
  change (_ && decide (_ < (108*256+1)*d + (hs.map mult).sum)) = true at ok
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp ok
  replace h2 := of_decide_eq_true h2
  by_contra hn
  have er := eval_eraseLits (lits c) (fields_lt (by decide) _ _) (applyHints db hs (times 9 d seed)) x
    (by intro l hl; cases e : truth x l; rfl; exact False.elim (hn ⟨l,hl,e⟩))
  have added := eval_applyHints db hs (times 9 d seed) x (fun z hz => prior _ (of_decide_eq_true ((List.all_eq_true.mp h1) z hz)))
  have ub := le_upper x 9 (eraseLits (lits c) (applyHints db hs (times 9 d seed)))
  rw [er] at ub; rw [eval_times] at added
  have init : eval 9 seed x = mass x := by simpa [seed_eq] using eval_initSlow 1 x
  rw [init] at added
  have hh := Nat.mul_le_mul_right d (show 108*256+1 ≤ mass x by omega)
  change upper 9 (eraseLits (lits c) (applyHints db hs (times 9 d seed))) < _ at h2
  rw [Nat.mul_comm (mass x) d] at hh; omega

end Erdos1020.Rows4.PB
