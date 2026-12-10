import Submission.Rows4Checker

/-!
# The 1112 row board on `Fin 19`

The four ordered blocks occupy labels `4*j,...,4*j+3` and the hole is
`{16,17,18}`. Full row numbers have four little-endian base-four digits.
Short number `256+64*j+t` omits block `j`; the three digits of `t` list
its values in the other three blocks in increasing block order.
-/
namespace Erdos1020.Rows4
open PB
abbrev Edge := Finset (Fin 19)

def slot (i j : Nat) : Nat :=
  if i < 256 then (i/4^j)%4 else
    let k := (i-256)/64
    if j=k then 4 else ((i-256)%64/4^(if j<k then j else j-1))%4

def below (p q : Nat) : Bool := (List.range 4).all fun j => slot p j ≤ slot q j

def place (i j : Nat) : Nat := if slot i j < 4 then 2^(4*j+slot i j) else 0
def rowMask (i : Nat) : Nat := place i 0 + place i 1 + place i 2 + place i 3

/-- Numbers 512..515 are the four blocks. 516..519 have the hole and a block's
first vertex. 520 is the extra arm at label 13. -/
def mask (i : Nat) : Nat := if i<512 then rowMask i else if i<516 then 15 <<< (4*(i-512))
  else (7 <<< 16) ||| (1 <<< (if i<520 then 4*(i-516) else 13))

def unpack (m : Nat) : Edge := Finset.univ.filter fun v => m.testBit v.val
def edge (i : Nat) : Edge := unpack (mask i)

theorem disjoint_unpack {a b : Nat} (h : a &&& b = 0) : Disjoint (unpack a) (unpack b) := by
  refine Finset.disjoint_left.mpr ?_; intro x hx hy
  have hx' : a.testBit x.val = true := (Finset.mem_filter.mp hx).2
  have hy' : b.testBit x.val = true := (Finset.mem_filter.mp hy).2
  have := Nat.testBit_and a b x.val
  simp [h,hx',hy'] at this

/-- No five pairwise disjoint present edges. -/
def NoFive (E : Finset Edge) : Prop := ∀ w : List Edge, w.length = 5 → (∀ e ∈ w, e ∈ E) → ¬ w.Pairwise Disjoint

/-- The family of optional rows (according to `x`) together with the nine mandatory edges. -/
def board (x : Model) : Finset Edge := (((Finset.range 521).filter fun i => 512 ≤ i ∨ x i).image edge)

def Down (x : Model) : Prop := ∀ p < 512, ∀ q < 512, below p q = true → x q = true → x p = true

structure Good (x : Model) : Prop where
  down : Down x
  noFive : NoFive (board x)

def domOK (c : Nat) : Bool := match lits c with
  | [a,b] => a%2 == 1 && b%2 == 0 && below (b/2) (a/2)
  | _ => false

theorem dom_sound (x : Model) (hg : Good x) (c : Nat) (ok : domOK c = true) : Satisfies x c := by
  unfold domOK at ok
  split at ok
  next a b hab =>
    obtain ⟨⟨h1,h2⟩,hle⟩ := Bool.and_eq_true_iff.mp ok |>.imp_left Bool.and_eq_true_iff.mp
    have ha : a < 1024 := fields_lt (by decide) _ _ a (by change a ∈ lits c; simp [hab])
    have hb : b < 1024 := fields_lt (by decide) _ _ b (by change b ∈ lits c; simp [hab])
    simp only [beq_iff_eq] at h1 h2
    by_cases hx : x (a/2) = true
    · refine ⟨b, by simp [hab], ?_⟩; simp [truth,h2,hg.down _ (by omega) _ (by omega) hle hx]
    · refine ⟨a, by simp [hab], ?_⟩; simp [truth,h1,hx]
  next => contradiction

def supports (c i : Nat) : Bool := if i<512 then
    (lits c).any (fun l => l%2 == 1 && below i (l/2)) else decide (i<521)

def matchOK (c w : Nat) : Bool :=
  let es := fields 1024 5 w
  es.all (supports c) && decide (es.Pairwise fun i j => mask i &&& mask j = 0)

private theorem fields_length (b n v : Nat) : (fields b n v).length = n := by
  induction n generalizing v <;> simp_all [fields]

theorem match_sound (x : Model) (hg : Good x) (c w : Nat) (ok : matchOK c w = true) : Satisfies x c := by
  let es := fields 1024 5 w
  change (_ && decide (es.Pairwise _)) = true at ok
  obtain ⟨ha,hd⟩ := Bool.and_eq_true_iff.mp ok
  by_contra hn
  apply hg.noFive (es.map edge) (by simp [es,fields_length]) _ (List.pairwise_map.mpr ((of_decide_eq_true hd).imp (fun hij => disjoint_unpack hij)))
  intro e he; obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he
  have ht := List.all_eq_true.mp ha i hi
  apply Finset.mem_image.mpr; refine ⟨i, Finset.mem_filter.mpr ?_, rfl⟩
  unfold supports at ht
  split at ht
  next hil =>
    obtain ⟨l,hl,hv⟩ := List.any_eq_true.mp ht
    obtain ⟨hneg,hbelow⟩ := Bool.and_eq_true_iff.mp hv
    have hb := fields_lt (by decide : 0 < 1024) _ _ l hl
    have hf : x (l/2) = true := by
      cases hh : x (l/2); · exfalso; exact hn ⟨l,hl, by simp [truth,eq_of_beq hneg, hh]⟩
      rfl
    exact ⟨Finset.mem_range.mpr (by omega), Or.inr (hg.down i hil _ (by omega) hbelow hf)⟩
  next hil => exact ⟨Finset.mem_range.mpr (of_decide_eq_true ht), Or.inl (by omega)⟩

/-- Row count interface. The index in `a3` includes the omitted column number. -/
def a3 (x : Model) : Nat := ((List.range 256).filter fun i => x (256+i)).length
def h4 (x : Model) : Nat := 256 - ((List.range 256).filter x).length

private theorem sum_if (li : List Nat) (pred : Nat → Bool) (v : Nat) :
    (li.map (fun i => if pred i then v else 0)).sum = v * (li.filter pred).length := by
  induction li with
  | nil => simp
  | cons i li ih => cases h : pred i <;> simp [h,ih,Nat.mul_add,Nat.add_comm]

set_option maxRecDepth 4096 in
theorem bound_of_mass (x : Model) (hm : mass x ≤ 108*256) : 67*a3 x ≤ 108*h4 x := by
  have eq : mass x = 108*((List.range 256).filter x).length + 67*a3 x := by
    unfold mass; rw [show (512 : Nat) = 256+256 by decide,List.range_add,List.map_append,List.sum_append,List.map_map]
    apply congrArg₂ Nat.add
    · calc _ = ((List.range 256).map fun i => if x i then 108 else 0).sum := by
             apply congrArg List.sum; apply List.map_congr_left; intro i hi; simp [wt, List.mem_range.mp hi]
           _ = _ := sum_if _ _ _
    · change ((List.range 256).map (fun i => if x (256+i) then wt (256+i) else 0)).sum = _
      have hz : ∀ i : Nat, wt (256+i) = 67 := by intro i; simp [wt]
      simp only [hz]; exact sum_if _ _ _
  have le := List.length_filter_le x (List.range 256)
  simp only [List.length_range] at le; rw [eq] at hm; unfold h4; omega

end Erdos1020.Rows4

namespace Erdos1020.Rows4.Cert
open PB
/-- 0 = dominance, 1 = a five-edge witness, 2 = weighted-clause proof.
The check compares the resulting upper bound with a *strict* violation. -/
def okAt (db : Nat → Nat) (i code : Nat) : Bool :=
  if code%4=0 then domOK (db i) else if code%4=1 then matchOK (db i) (code/4) else
    check db i (db i) ((code/4)%256) ((code/1024)%1024) (code/1048576)

theorem okAt_sound (db : Nat → Nat) (i code : Nat) (ok : okAt db i code = true)
    {x : Model} (hg : Good x) (hm : 108*256 < mass x) (h : ∀ j < i, Satisfies x (db j)) : Satisfies x (db i) := by
  unfold okAt at ok; split at ok
  · exact dom_sound x hg _ ok
  · split at ok
    · exact match_sound x hg _ _ ok
    · exact check_sound db _ _ _ _ _ ok x hm h

def batch (db rule : Nat → Nat) (lo n : Nat) : Bool := (List.range' lo n).all fun i => okAt db i (rule i)

def Initial (db : Nat → Nat) (n : Nat) (x : Model) : Prop := ∀ i < n, Satisfies x (db i)

theorem extend (db rule : Nat → Nat) (lo n : Nat) (ok : batch db rule lo n = true)
    {x : Model} (hg : Good x) (hm : 108*256 < mass x) (pre : Initial db lo x) : Initial db (lo+n) x := by
  intro i hi; induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases he : i < lo; · exact pre i he
    have mem : i ∈ List.range' lo n := List.mem_range'.mpr ⟨i-lo,by omega,by omega⟩
    exact okAt_sound db i _ (List.all_eq_true.mp ok i mem) hg hm (fun j hj => ih j hj (by omega))
end Erdos1020.Rows4.Cert
