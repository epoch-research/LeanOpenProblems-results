import Submission.PacketVolume
import Submission.Packed

/-!
# A transport certificate for the finite rank-four tradeoff

`Cut` checks a perfect packet partition dominated by a few tested generators
and the two fixed positive edges. In the dual each cut makes a demand at
each of its (nonfixed) generators. A single dissection of the ordered simplex
pays these demands: a whole box may split its budget amongst generators
below its least point. No list of all quadruples is materialized by the
checker. Unpaid units are worst-case losses. Equality of the supply and demand
ledgers is checked exactly in a power-of-two base with bounded digit mass.
-/

namespace Erdos1020.RankFourFlow
open Finset RankFourBox

/-- Natural-number quadruples are one-based. Each generator is stored in 4
seven-bit fields; this coding need not be injective for soundness. -/
def unpack (v : ℕ) : Tuple := ((v >>> 21)%128, (v >>> 14)%128, (v >>> 7)%128, v%128)

/-- Packed lookup table of tested quadruples, with safe zero padding. -/
def lookup (tab i : ℕ) : Tuple := unpack ((tab >>> (28*i)) % 268435456)

def valid (n : ℕ) (q : Tuple) : Prop := 0 < q.1 ∧ asc q ∧ q.2.2.2 ≤ n
instance (n : ℕ) (q : Tuple) : Decidable (valid n q) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def star (k : ℕ) : Tuple := (k,k+1,k+2,k+3)
def tail (k : ℕ) : Tuple := (1,2,3,4*k)

def verts (q : Tuple) := [q.1, q.2.1, q.2.2.1, q.2.2.2]

def allRows (n : ℕ) := ordered (1,1,1,1) (n,n,n,n)

theorem mem_allRows {n : ℕ} {q : Tuple} : q ∈ allRows n ↔ valid n q := by
  rcases q with ⟨a,b,c,d⟩; simp only [allRows, ordered, points, valid, asc, mem_product, mem_filter, mem_Icc]; omega

/-- Missing-row indicators. Monotonicity is required only on actual rows. -/
structure Model (k : ℕ) (v : Tuple → ℕ) : Prop where
  low : ∀ q, v q ≤ 1
  up : ∀ p q, valid (4*k) p → valid (4*k) q → p ≤ q → v p ≤ v q
  cover : ∀ rows : List Tuple, rows.length = k → (∀ q ∈ rows, valid (4*k) q) →
    (rows.flatMap verts).Nodup → ∃ q ∈ rows, v q = 1
  starZero : v (star k) = 0
  tailZero : v (tail k) = 0

/-- Binary ledger keeps the recursion depth logarithmic for generated charge lists. -/
inductive Bag where
  | empty
  | atom (id units : ℕ)
  | add (s t : Bag)
  deriving Inhabited
namespace Bag

def value (f : ℕ → ℕ) : Bag → ℕ
  | empty => 0
  | atom i w => w*f i
  | add s t => value f s + value f t

def mass : Bag → ℕ
  | empty => 0
  | atom _ w => w
  | add s t => mass s + mass t

def code (bits : ℕ) : Bag → ℕ
  | empty => 0
  | atom i w => w <<< (bits*i)
  | add s t => code bits s + code bits t

private def maxId : Bag → ℕ
  | empty => 0
  | atom i _ => i
  | add s t => max s.maxId t.maxId

private def terms (n : ℕ) : Bag → Packed.Terms (n+1)
  | empty => []
  | atom i w => [(Fin.ofNat (n+1) i,w)]
  | add s t => terms n s ++ terms n t

private theorem rep (n bits : ℕ) (f : ℕ → ℕ) (a : Bag) (hn : a.maxId ≤ n) :
    Packed.mass (a.terms n) = a.mass ∧ Packed.encode (a.terms n) bits = a.code bits ∧
    Packed.eval (a.terms n) (fun i ↦ f i.val) = a.value f := by
  induction a with
  | empty => simp [terms, mass, code, value, Packed.mass, Packed.encode]
  | atom i w =>
    have hi : i < n+1 := by simpa [maxId, Nat.lt_succ_iff] using hn
    simp [terms, mass, code, value, Packed.mass, Packed.encode, Nat.mod_eq_of_lt hi]
  | add s t ihs iht =>
    obtain ⟨hs,ht⟩ := max_le_iff.mp hn
    obtain ⟨m,c,v⟩ := ihs hs; obtain ⟨m',c',v'⟩ := iht ht
    simp only [Packed.mass] at m m'; simp only [Packed.encode] at c c'
    simp [terms, mass, code, value, Packed.mass, Packed.encode, m,m',c,c',v,v']

theorem value_eq (a b : Bag) (bits : ℕ) (hm : a.mass < 2^bits) (hm' : b.mass < 2^bits)
    (he : a.code bits = b.code bits) (f : ℕ → ℕ) : a.value f = b.value f := by
  let n := max a.maxId b.maxId
  obtain ⟨am,ac,av⟩ := rep n bits f a (le_max_left ..)
  obtain ⟨bm,bc,bv⟩ := rep n bits f b (le_max_right ..)
  rw [←av,←bv]; apply Packed.eval_eq_of_check _ _ bits (am ▸ hm) (bm ▸ hm') (ac.trans (he.trans bc.symm))

theorem value_le_mass {f : ℕ → ℕ} (hf : ∀ i, f i ≤ 1) (a : Bag) : a.value f ≤ a.mass := by
  induction a with
  | empty => rfl
  | atom i w => simpa [value,mass] using Nat.mul_le_mul_left w (hf i)
  | add s t hs ht => exact add_le_add hs ht

def pay (xs : List (ℕ × ℕ)) : Bag := xs.foldr (fun p s ↦ .add (.atom p.1 p.2) s) .empty

lemma pay_zero (xs : List (ℕ × ℕ)) {f : ℕ → ℕ} (h : ∀ p ∈ xs, f p.1 = 0) :
    (pay xs).value f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [pay, value, h x (by simp), show (xs.foldr _ empty).value f = 0 from ih (by grind)]
end Bag

/-- A packet with first row `base` encoded in base 128 and all its translates
by `0, ..., span-1`. -/
abbrev Packet := ℕ × ℕ

def shift (p : Tuple) (j : ℕ) : Tuple := (p.1+j,p.2.1+j,p.2.2.1+j,p.2.2.2+j)

def Packet.rows (p : Packet) := (List.range p.1).map (shift (unpack p.2))

structure Cut where
  weight : ℕ
  ids : List ℕ
  packs : List Packet
  deriving Inhabited

def Cut.demand (c : Cut) := Bag.pay (c.ids.map (·,c.weight))

def Cut.ok (k tab : ℕ) (c : Cut) : Bool :=
  let rows := c.packs.flatMap Packet.rows
  rows.length == k && decide (rows.flatMap verts).Nodup &&
    rows.all (fun p ↦ decide (valid (4*k) p) &&
      (decide (p ≤ star k) || decide (p ≤ tail k) ||
        c.ids.any (fun i ↦ decide (valid (4*k) (lookup tab i) ∧ p ≤ lookup tab i))))

private theorem demand_single (ids : List ℕ) (w i : ℕ) (f : ℕ → ℕ) (hi : i ∈ ids) :
    w * f i ≤ (Bag.pay (ids.map (·,w))).value f := by
  induction ids with
  | nil => simp at hi
  | cons a l ih =>
    change w*f i ≤ w*f a + (Bag.pay (l.map (·,w))).value f
    rcases List.mem_cons.mp hi with rfl | h
    · omega
    · exact (ih h).trans (Nat.le_add_left ..)

theorem Cut.sound {k tab : ℕ} (hk : 1 ≤ k) {v : Tuple → ℕ} (h : Model k v)
    (c : Cut) (hc : c.ok k tab) : c.weight ≤ c.demand.value (fun i ↦ v (lookup tab i)) := by
  simp only [Cut.ok, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, List.any_eq_true] at hc
  obtain ⟨⟨hl,hn⟩,hv⟩ := hc
  obtain ⟨p,hp,hp1⟩ := h.cover _ hl (fun q hq ↦ (hv q hq).1) hn
  obtain ⟨hpv,(hs | ht) | ⟨i,hi,htv,hd⟩⟩ := hv p hp
  · have hx := h.up _ _ hpv (show valid (4*k) (star k) by simp only [valid,star,asc]; omega) hs
    rw [h.starZero,hp1] at hx; omega
  · have hx := h.up _ _ hpv (show valid (4*k) (tail k) by simp only [valid,tail,asc]; omega) ht
    rw [h.tailZero,hp1] at hx; omega
  · have hx := h.up _ _ hpv htv hd; rw [hp1] at hx
    exact (by simpa using Nat.mul_le_mul_left c.weight hx : c.weight ≤ c.weight * v (lookup tab i)).trans
      (demand_single c.ids c.weight i (fun j ↦ v (lookup tab j)) hi)

/-- Chunk tree of packet cuts. -/
inductive Cuts where
  | leaf (c : Cut)
  | join (a b : Cuts)
  deriving Inhabited

def Cuts.ok (k tab : ℕ) : Cuts → Bool
  | .leaf c => c.ok k tab
  | .join a b => a.ok k tab && b.ok k tab

def Cuts.demand : Cuts → Bag
  | .leaf c => c.demand
  | .join a b => a.demand.add b.demand

def Cuts.weight : Cuts → ℕ
  | .leaf c => c.weight
  | .join a b => a.weight + b.weight

theorem Cuts.sound {k tab : ℕ} (hk : 1 ≤ k) {v : Tuple → ℕ} (h : Model k v)
    (cs : Cuts) (hc : cs.ok k tab) : cs.weight ≤ cs.demand.value (fun i ↦ v (lookup tab i)) := by
  induction cs with
  | leaf c => exact c.sound hk h hc
  | join a b ha hb => obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hc; exact add_le_add (ha h₁) (hb h₂)

/-- The least possible coordinate values of an increasing tuple in a box. -/
def floorQ (l : Tuple) : Tuple :=
  let b := max l.2.1 (l.1+1); let c := max l.2.2.1 (b+1); (l.1,b,c,max l.2.2.2 (c+1))

private theorem floor_le {l u q : Tuple} (hq : q ∈ ordered l u) : floorQ l ≤ q := by
  rcases q with ⟨a,b,c,d⟩; simp only [ordered,points,asc,mem_product,mem_filter,mem_Icc] at hq
  simp only [floorQ, Prod.le_def]; omega

/-- Use axes 0,1,2,3 (other numbers safely act on the last coordinate). -/
def leftEnd (u : Tuple) (ax s : ℕ) : Tuple := match ax with
  | 0 => (min u.1 s,u.2)
  | 1 => (u.1,min u.2.1 s,u.2.2)
  | 2 => (u.1,u.2.1,min u.2.2.1 s,u.2.2.2)
  | _+3 => (u.1,u.2.1,u.2.2.1,min u.2.2.2 s)

def rightStart (l : Tuple) (ax s : ℕ) : Tuple := match ax with
  | 0 => (max l.1 (s+1),l.2)
  | 1 => (l.1,max l.2.1 (s+1),l.2.2)
  | 2 => (l.1,l.2.1,max l.2.2.1 (s+1),l.2.2.2)
  | _+3 => (l.1,l.2.1,l.2.2.1,max l.2.2.2 (s+1))

private theorem cutAt (l u : Tuple) (ax s : ℕ) :
    ordered l u = ordered l (leftEnd u ax s) ∪ ordered (rightStart l ax s) u ∧
    Disjoint (ordered l (leftEnd u ax s)) (ordered (rightStart l ax s) u) := by
  constructor
  · ext ⟨a,b,c,d⟩; rcases ax with _|_|_|ax <;>
      simp only [ordered,points,mem_filter,mem_product,mem_Icc,mem_union,asc,leftEnd,rightStart] <;> omega
  · apply disjoint_left.mpr; rintro ⟨a,b,c,d⟩; rcases ax with _|_|_|ax <;>
      simp only [ordered,points,mem_filter,mem_product,mem_Icc,leftEnd,rightStart] <;> omega

def wt (n w₁ w₂ : ℕ) (p : Tuple) := if p.2.2.2 = n then w₂ else w₁

def cheap (n w₁ w₂ : ℕ) (l u : Tuple) :=
  if u.2.2.2 < n then w₁ else if l.2.2.2 = n then w₂ else min w₁ w₂

private theorem cheap_le {n w₁ w₂ : ℕ} {l u q : Tuple} (hq : q ∈ ordered l u) (hv : valid n q) :
    cheap n w₁ w₂ l u ≤ wt n w₁ w₂ q := by
  rcases q with ⟨a,b,c,d⟩
  simp only [ordered, points, mem_product, mem_filter, mem_Icc, asc] at hq
  simp only [valid,asc] at hv; simp only [cheap,wt]; split_ifs <;> omega

inductive Tree where
  | pay (payments : List (ℕ × ℕ))
  | fork (axis high : ℕ) (a b : Tree)
  deriving Inhabited

def Tree.supply : Tree → Bag
  | .pay xs => Bag.pay xs
  | .fork _ _ a b => a.supply.add b.supply

def Tree.ok (tab n w₁ w₂ D : ℕ) (l u : Tuple) : Tree → Bool
  | .pay xs => (Bag.pay xs).mass ≤ D * cheap n w₁ w₂ l u * fastVolume l u &&
      xs.all (fun x ↦ decide (valid n (lookup tab x.1) ∧ lookup tab x.1 ≤ floorQ l))
  | .fork axis high a b => a.ok tab n w₁ w₂ D l (leftEnd u axis high) &&
      b.ok tab n w₁ w₂ D (rightStart l axis high) u

theorem Tree.sound {k tab w₁ w₂ D : ℕ} {v : Tuple → ℕ} (h : Model k v)
    (p : Tree) (l u : Tuple) (hv : ∀ q ∈ ordered l u, valid (4*k) q)
    (hp : p.ok tab (4*k) w₁ w₂ D l u) :
    p.supply.value (fun i ↦ v (lookup tab i)) ≤ ∑ q ∈ ordered l u, (D*wt (4*k) w₁ w₂ q)*v q := by
  induction p generalizing l u with
  | pay xs =>
    obtain ⟨hm,hx⟩ : (Bag.pay xs).mass ≤ _ ∧ ∀ x ∈ xs, valid (4*k) (lookup tab x.1) ∧ lookup tab x.1 ≤ floorQ l := by
      simpa only [Tree.ok,fastVolume_eq,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] using hp
    by_cases hz : ∃ q ∈ ordered l u, v q = 0
    · obtain ⟨q,hq,hz⟩ := hz; change (Bag.pay _).value _ ≤ _; rw [Bag.pay_zero]; exact Nat.zero_le _
      intro x hi; obtain ⟨hvx,hlx⟩ := hx x hi
      have := h.up _ _ hvx (hv _ hq) (hlx.trans (floor_le hq)); omega
    · calc
        _ ≤ (Bag.pay xs).mass := Bag.value_le_mass (fun i ↦ h.low (lookup tab i)) _
        _ ≤ D * cheap (4*k) w₁ w₂ l u * volume l u := hm
        _ = ∑ _q ∈ ordered l u, D * cheap (4*k) w₁ w₂ l u := by simp [card_ordered, Nat.mul_comm]
        _ ≤ _ := sum_le_sum (fun q hq ↦ by
          have h₁ : 1 ≤ v q := by have : v q ≠ 0 := fun he ↦ hz ⟨q,hq,he⟩; omega
          simpa using Nat.mul_le_mul (Nat.mul_le_mul_left D (cheap_le hq (hv q hq))) h₁)
  | fork ax s a b ha hb =>
    obtain ⟨h₁,h₂⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨he,hd⟩ := cutAt l u ax s
    rw [he] at hv ⊢; rw [sum_union hd]
    exact add_le_add (ha _ _ (fun q hq ↦ hv q (mem_union_left _ hq)) h₁)
      (hb _ _ (fun q hq ↦ hv q (mem_union_right _ hq)) h₂)

/-- `loss` contains the unpaid demand -- in the worst case all of it is lost. -/
def checkAccount (bits target : ℕ) (cs : Cuts) (tr : Tree) (loss : Bag) : Bool :=
  let s := tr.supply.add loss
  cs.demand.mass < 2^bits && s.mass < 2^bits && cs.demand.code bits == s.code bits &&
    target + loss.mass ≤ cs.weight

/-- Low-level finite checker; no LP, no order-arc or transport oracle is trusted.
The three proof premises are separate to permit chunked kernel replay. -/
theorem sound {k tab w₁ w₂ D bits target : ℕ} (hk : 1 ≤ k) (hD : 0 < D) (cs : Cuts) (tr : Tree)
    (loss : Bag) (hc : cs.ok k tab) (ht : tr.ok tab (4*k) w₁ w₂ D (1,1,1,1) (4*k,4*k,4*k,4*k))
    (ha : checkAccount bits (D*target) cs tr loss) {v : Tuple → ℕ} (h : Model k v) :
    target ≤ ∑ q ∈ allRows (4*k), wt (4*k) w₁ w₂ q * v q := by
  simp only [checkAccount,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ha
  obtain ⟨⟨⟨hM,hM'⟩,hEq⟩,hT⟩ := ha
  let f := fun i ↦ v (lookup tab i)
  have eqv := Bag.value_eq _ _ bits hM hM' hEq f
  have h₁ := cs.sound hk h hc
  have h₂ := tr.sound h _ _ (fun _ hq ↦ mem_allRows.mp hq) ht
  have h₃ := loss.value_le_mass (fun i ↦ h.low (lookup tab i))
  change cs.demand.value f = tr.supply.value f + loss.value f at eqv
  apply Nat.le_of_mul_le_mul_left (c := D)
  · rw [Finset.mul_sum]; simp only [← Nat.mul_assoc]
    change cs.weight ≤ cs.demand.value f at h₁
    change loss.value f ≤ loss.mass at h₃
    change tr.supply.value f ≤ ∑ q ∈ allRows _, _ at h₂
    omega
  · exact hD

end Erdos1020.RankFourFlow
