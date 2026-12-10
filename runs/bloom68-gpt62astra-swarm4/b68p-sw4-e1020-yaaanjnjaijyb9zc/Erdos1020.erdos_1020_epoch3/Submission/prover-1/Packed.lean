import FormalConjecturesUtil

/-! # Exact sparse 0-1 linear certificates

Check an integer combination of inequalities by packing its two coefficient vectors
as integers in base `2^bits`. Bounding the sum of the coefficients prevents carries.
The positivity of split variables allows extra lower/upper-bound slack constraints.
-/
namespace Erdos1020.Packed
open Finset

abbrev Terms (n : ℕ) := List (Fin n × ℕ)

variable {n : ℕ}

def eval (s : Terms n) (v : Fin n → ℕ) : ℕ := (s.map fun t => t.2 * v t.1).sum

def mass (s : Terms n) : ℕ := (s.map Prod.snd).sum

def encode (s : Terms n) (bits : ℕ) : ℕ := (s.map fun t => t.2 <<< (bits * t.1.val)).sum

def scale (w : ℕ) (s : Terms n) : Terms n := s.map (fun t ↦ (t.1,w*t.2))

@[simp] lemma eval_nil (v : Fin n → ℕ) : eval [] v = 0 := rfl
@[simp] lemma eval_cons (t : Fin n × ℕ) (s : Terms n) (v : Fin n → ℕ) :
    eval (t::s) v = t.2*v t.1 + eval s v := by simp [eval]
@[simp] lemma eval_append (s t : Terms n) (v : Fin n → ℕ) : eval (s++t) v = eval s v + eval t v := by simp [eval]
@[simp] lemma eval_scale (w : ℕ) (s : Terms n) (v : Fin n → ℕ) : eval (scale w s) v = w*eval s v := by
  simp [eval, scale, List.map_map, Function.comp_def, mul_assoc, List.sum_map_mul_left]
lemma eval_le_mass (s : Terms n) {v : Fin n → ℕ} (hv : ∀ i, v i ≤ 1) : eval s v ≤ mass s :=
  List.sum_le_sum fun (t : Fin n × ℕ) _ => by exact (Nat.mul_le_mul_left t.2 (hv t.1)).trans_eq (mul_one t.2)

/-- Coefficient of variable `i` in a sparse list. -/
def coeff (s : Terms n) (i : Fin n) : ℕ := eval s (fun j => if i=j then 1 else 0)

lemma eval_eq (s : Terms n) (v : Fin n → ℕ) : eval s v = ∑ i : Fin n, coeff s i * v i := by
  induction s with
  | nil => simp [coeff]
  | cons t s ih =>
    simp only [eval_cons, coeff, add_mul, sum_add_distrib, mul_ite, mul_zero, mul_one,
      ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true] at *
    rw [ih]

lemma encode_eq (s : Terms n) (bits : ℕ) : encode s bits = ∑ i : Fin n, coeff s i * (2^bits)^i.val := by
  rw [← eval_eq]
  simp [encode, eval, Nat.shiftLeft_eq, pow_mul]

private lemma unique_digits (b : ℕ) {x y : Fin n → ℕ} (hb : 0 < b)
    (hx : ∀ i, x i < b) (hy : ∀ i, y i < b)
    (heq : ∑ i : Fin n, x i * b^i.val = ∑ i : Fin n, y i * b^i.val) : x = y := by
  induction n with
  | zero => ext i; exact i.elim0
  | succ n ih =>
    have f (z : Fin (n+1) → ℕ) : ∑ i : Fin (n+1), z i*b^i.val =
        z 0 + b * (∑ j : Fin n, z j.succ*b^j.val) := by
      rw [Fin.sum_univ_succ, mul_sum]
      simp [pow_succ, mul_left_comm, mul_comm]
    rw [f, f] at heq
    have hm := congrArg (· % b) heq
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hx 0), Nat.mod_eq_of_lt (hy 0)] at hm
    rw [hm] at heq
    have he := ih (x := fun i => x i.succ) (y := fun i => y i.succ)
      (fun i => hx i.succ) (fun i => hy i.succ) (Nat.mul_left_cancel hb (Nat.add_left_cancel heq))
    funext i; exact Fin.cases hm (fun j => congrFun he j) i

lemma eval_eq_of_check (s t : Terms n) (bits : ℕ) (hs : mass s < 2^bits)
    (ht : mass t < 2^bits) (h : encode s bits = encode t bits) (v : Fin n → ℕ) :
    eval s v = eval t v := by
  have hbd (p : Terms n) (i : Fin n) : coeff p i ≤ mass p :=
    eval_le_mass p fun j => by split <;> omega
  have hd := unique_digits (2^bits) (by positivity) (fun i => (hbd s i).trans_lt hs)
    (fun i => (hbd t i).trans_lt ht) (by simpa only [encode_eq] using h)
  simp only [eval_eq, hd]

structure Row (n : ℕ) where
  pos : Terms n
  neg : Terms n
  bound : ℤ
  deriving Repr, Inhabited

def Row.value (r : Row n) (v : Fin n → ℕ) : ℤ := (eval r.pos v : ℤ) - eval r.neg v
abbrev Row.Holds (r : Row n) (v : Fin n → ℕ) : Prop := r.value v ≤ r.bound

def nilRow (n : ℕ) : Row n := ⟨[],[],0⟩

def plus (a b : Row n) : Row n := ⟨a.pos++b.pos, a.neg++b.neg, a.bound+b.bound⟩

def scaled (w : ℕ) (r : Row n) : Row n := ⟨scale w r.pos, scale w r.neg, w*r.bound⟩

lemma plus_holds {v : Fin n → ℕ} {a b : Row n} (ha : a.Holds v) (hb : b.Holds v) :
    (plus a b).Holds v := by
  simp only [Row.Holds, Row.value, plus, eval_append, Nat.cast_add] at *; omega
lemma scaled_holds {v : Fin n → ℕ} {a : Row n} (w : ℕ) (ha : a.Holds v) : (scaled w a).Holds v := by
  simpa only [Row.Holds, Row.value, scaled, eval_scale, Nat.cast_mul, mul_sub] using
    mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℤ) w)

/-- Sum rows indexed by `y.fst`, each with its nonnegative integer multiplier `y.snd`. -/
def combination (rows : Array (Row n)) (ys : List (ℕ × ℕ)) : Row n :=
  ys.foldr (fun iw tail => plus (scaled iw.2 (rows[iw.1]?.getD (nilRow n))) tail) (nilRow n)
lemma combination_holds {v : Fin n → ℕ} {rows : Array (Row n)}
    (h : ∀ a ∈ rows, a.Holds v) (ys : List (ℕ × ℕ)) : (combination rows ys).Holds v := by
  induction ys with
  | nil => simp [combination, Row.Holds, Row.value, nilRow]
  | cons iw tl ih =>
    change (plus (scaled iw.2 (rows[iw.1]?.getD (nilRow n))) (combination rows tl)).Holds v
    refine plus_holds (scaled_holds _ ?_) ih
    by_cases hi : iw.1 < rows.size
    · simpa [hi] using h rows[iw.1] (Array.getElem_mem hi)
    · simp [hi, Row.Holds, Row.value, nilRow]

/-- Sparse positive compensation `up`, negative compensation `lo` in a leaf bound. -/
def checkLeaf (obj c : Row n) (bits d : ℕ) (up lo : Terms n) : Bool :=
  let s := scale d obj.pos ++ c.neg ++ lo
  let t := scale d obj.neg ++ c.pos ++ up
  mass s < 2^bits && mass t < 2^bits && encode s bits == encode t bits &&
    c.bound + mass up < d*(obj.bound+1)

theorem leaf_sound {v : Fin n → ℕ} (hv : ∀ i, v i ≤ 1) {obj c : Row n} {bits d : ℕ}
    {up lo : Terms n} (hc : c.Holds v) (chk : checkLeaf obj c bits d up lo) : obj.Holds v := by
  simp only [checkLeaf, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at chk
  obtain ⟨⟨⟨hS,hT⟩,hP⟩,hB⟩ := chk
  have hEQ := eval_eq_of_check _ _ bits hS hT hP v
  simp only [eval_append, eval_scale] at hEQ
  have hUP := eval_le_mass up hv
  unfold Row.Holds Row.value at *
  have heqInt : (d : ℤ)* ↑(eval obj.pos v) + ↑(eval c.neg v) + ↑(eval lo v) =
      d * ↑(eval obj.neg v) + ↑(eval c.pos v) + ↑(eval up v) := by exact_mod_cast hEQ
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left (by omega : obj.bound+1 ≤ (eval obj.pos v : ℤ)-eval obj.neg v)
    (Nat.cast_nonneg (α := ℤ) d)
  rw [mul_sub] at hh
  omega

/-- Clausal input: prohibit all `yes` variables true with all `no` variables false. -/
def clause (yes no : List (Fin n)) : Row n :=
  ⟨yes.map (·,1), no.map (·,1), yes.length - (1 : ℤ)⟩

theorem clause_holds {v : Fin n → ℕ} (hv : ∀ i, v i ≤ 1) {yes no : List (Fin n)}
    (h : ¬ ((∀ i ∈ yes, v i = 1) ∧ (∀ i ∈ no, v i = 0))) : (clause yes no).Holds v := by
  simp only [Row.Holds, Row.value, clause, eval, List.map_map, Function.comp_def, one_mul]
  change ((yes.map v).sum : ℤ) - (no.map v).sum ≤ (yes.length : ℤ)-1
  have hyes : (yes.map v).sum ≤ yes.length := by
    simpa using List.sum_le_sum (l := yes) (f := v) (g := fun _ ↦ 1) fun i _ => hv i
  by_cases h₁ : ∀ i ∈ yes, v i = 1
  · have hn : ¬ (∀ i ∈ no, v i = 0) := fun hh => h ⟨h₁,hh⟩
    push Not at hn
    obtain ⟨j,hj,hj'⟩ := hn
    have : 0 < (no.map v).sum := by
      simpa using List.sum_lt_sum (l := no) (fun _ ↦ 0) v (fun i _ ↦ Nat.zero_le _)
        ⟨j,hj,Nat.pos_of_ne_zero hj'⟩
    omega
  · push Not at h₁
    obtain ⟨j,hj,hj'⟩ := h₁
    have : (yes.map v).sum < yes.length := by
      simpa using List.sum_lt_sum (l := yes) v (fun _ ↦ 1) (fun i _ ↦ hv i)
        ⟨j,hj,lt_of_le_of_ne (hv j) hj'⟩
    omega

def branchRow (i : Fin n) (b : Bool) : Row n := if b then ⟨[],[(i,1)],-1⟩ else ⟨[(i,1)],[],0⟩
lemma branch_holds (i : Fin n) (b : Bool) {v : Fin n → ℕ} (h : v i=if b then 1 else 0) :
    (branchRow i b).Holds v := by cases b <;> simp_all [branchRow, Row.Holds, Row.value]

inductive Cert (n : ℕ) where
  | leaf (bits denom : ℕ) (dual : List (ℕ × ℕ)) (up lo : Terms n)
  | branch (i : Fin n) (cf ct : Cert n)
  deriving Repr

def Cert.check (a : Row n) (rows : Array (Row n)) : Cert n → Bool
  | .leaf b d ys u l => checkLeaf a (combination rows ys) b d u l
  | .branch i cf ct => cf.check a (rows.push (branchRow i false)) && ct.check a (rows.push (branchRow i true))

theorem Cert.sound (a : Row n) {rows : Array (Row n)} {v : Fin n → ℕ}
    (hv : ∀ i, v i ≤ 1) (hr : ∀ r ∈ rows, r.Holds v) (c : Cert n)
    (hc : c.check a rows) : a.Holds v := by
  induction c generalizing rows with
  | leaf b d ys u l => exact leaf_sound hv (combination_holds hr ys) hc
  | branch i cf ct ihf iht =>
    obtain ⟨hf, ht⟩ : cf.check a (rows.push (branchRow i false)) ∧
        ct.check a (rows.push (branchRow i true)) := by simpa [Cert.check] using hc
    by_cases hi : v i = 0
    · apply ihf _ hf; intro a ha; rcases Array.mem_push.mp ha with h|rfl
      · exact hr _ h
      · exact branch_holds i _ hi
    · apply iht _ ht; intro a ha; rcases Array.mem_push.mp ha with h|rfl
      · exact hr _ h
      · exact branch_holds i _ (by simp; have := hv i; omega)

end Erdos1020.Packed
