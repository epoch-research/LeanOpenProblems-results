import Submission.Cuts

/-! # Five-vertex cut inequalities

We sum a function of five ordered vertices, allowing repetitions. The first three
vertices are anchors for a cut; the last two are the ends of a potential edge.
There are two kinds of squares we can add (rooted at three vertices or at one),
and differences under permutations of the vertices integrate to zero. Thus a
pointwise inequality on the ten adjacency bits suffices for a bound on the cut.
-/

open SimpleGraph Finset
namespace Erdos23.Five

/-- Upper triangle on the vertices `x, y, z, u, v`, ordered by columns. -/
structure Row where
  xy : Bool
  xz : Bool
  yz : Bool
  xu : Bool
  yu : Bool
  zu : Bool
  xv : Bool
  yv : Bool
  zv : Bool
  uv : Bool

def Row.swap (r : Row) : Row :=
  ⟨r.xy, r.yz, r.xz, r.yu, r.xu, r.zu, r.yv, r.xv, r.zv, r.uv⟩

def Row.rot (r : Row) : Row :=
  ⟨r.yz, r.yu, r.zu, r.yv, r.zv, r.uv, r.xy, r.xz, r.xu, r.xv⟩

def Row.ok (r : Row) : Bool :=
  !(r.xy && r.xz && r.yz) && !(r.xy && r.xu && r.yu) &&
  !(r.xz && r.xu && r.zu) && !(r.yz && r.yu && r.zu) &&
  !(r.xy && r.xv && r.yv) && !(r.xz && r.xv && r.zv) &&
  !(r.yz && r.yv && r.zv) && !(r.xu && r.xv && r.uv) &&
  !(r.yu && r.yv && r.uv) && !(r.zu && r.zv && r.uv)

def both (f : Bool → Bool) : Bool := f false && f true

def check (f : Row → Bool) : Bool :=
  both fun a => both fun b => both fun c => both fun d => both fun e =>
  both fun g => both fun h => both fun i => both fun j => both fun k =>
    let r : Row := ⟨a,b,c,d,e,g,h,i,j,k⟩
    if r.ok then f r else true

lemma both_spec (f : Bool → Bool) (h : both f = true) (x : Bool) : f x = true := by
  rw [both, Bool.and_eq_true] at h
  cases x
  · exact h.1
  · exact h.2

lemma check_spec (f : Row → Bool) (h : check f = true) (r : Row) (hr : r.ok = true) :
    f r = true := by
  obtain ⟨a,b,c,d,e,g,i,j,k,l⟩ := r
  unfold check at h
  have eq := both_spec _ h a
  have eq := both_spec _ eq b
  have eq := both_spec _ eq c
  have eq := both_spec _ eq d
  have eq := both_spec _ eq e
  have eq := both_spec _ eq g
  have eq := both_spec _ eq i
  have eq := both_spec _ eq j
  have eq := both_spec _ eq k
  have eq := both_spec _ eq l
  simpa only [hr, ↓reduceIte] using eq

abbrev One := Bool → Bool → Bool → ℤ
abbrev Three := Bool → Bool → Bool → One

def square1 (f : One) (r : Row) : ℤ :=
  f r.xy r.xz r.yz * f r.xu r.xv r.uv

def square3 (f : Three) (r : Row) : ℤ :=
  f r.xy r.xz r.yz r.xu r.yu r.zu * f r.xy r.xz r.yz r.xv r.yv r.zv

def squares {α : Type} (s : α → Row → ℤ) : List α → Row → ℤ
  | [], _ => 0
  | f :: fs, r => s f r + squares s fs r

/-- Use the union of two or three neighborhoods, with a weight depending just on
adjacencies between the anchors. `num / den` bounds the *ordered* monochromatic
edge density. The offset and slope allow a density constraint on the input. -/
structure Rule where
  take3 : Bool
  weight : Bool → Bool → Bool → ℕ
  num : ℕ
  den : ℕ
  offset : ℕ
  slope : ℕ

def inside (t a b c : Bool) : Bool := a || b || (t && c)

def mono (t : Bool) (r : Row) : ℤ :=
  if r.uv && (inside t r.xu r.yu r.zu == inside t r.xv r.yv r.zv) then 1 else 0

def cost (b : Rule) (r : Row) : ℤ :=
  b.weight r.xy r.xz r.yz * ((b.den : ℤ) * mono b.take3 r - b.num)

def price (b : Rule) (r : Row) : ℤ :=
  (b.offset : ℤ) - if r.xy then (b.slope : ℤ) else 0

structure Cert where
  one : List One
  three : List Three
  trans : Row → ℤ
  cycle : Row → ℤ

def score (b : Rule) (c : Cert) (r : Row) : ℤ :=
  cost b r + price b r + squares square1 c.one r + squares square3 c.three r +
    (c.trans r - c.trans r.swap) + (c.cycle r - c.cycle r.rot)

def passes (b : Rule) (c : Cert) : Bool := check (fun r => decide (score b c r < 0))

noncomputable section
variable {V : Type} [Fintype V] (G : SimpleGraph V)

open scoped Classical in
def adj (x y : V) : Bool := decide (G.Adj x y)

omit [Fintype V] in
lemma adj_symm (x y : V) : adj G x y = adj G y x := by
  simp [adj, adj_comm]

def row (x y z u v : V) : Row :=
  ⟨adj G x y, adj G x z, adj G y z, adj G x u, adj G y u, adj G z u,
    adj G x v, adj G y v, adj G z v, adj G u v⟩

omit [Fintype V] in
lemma row_ok (h : G.CliqueFree 3) (x y z u v : V) : (row G x y z u v).ok = true := by
  classical
  have ht (a b c : V) : (!(adj G a b && adj G a c && adj G b c)) = true := by
    by_cases hab : G.Adj a b
    · by_cases hac : G.Adj a c
      · have hbc : ¬G.Adj b c := fun hbc => h {a,b,c} (is3Clique_triple_iff.mpr ⟨hab,hac,hbc⟩)
        simp [adj, hbc]
      · simp [adj, hac]
    · simp [adj, hab]
  simp only [Row.ok, row, Bool.and_eq_true]
  repeat' first | exact ht _ _ _ | constructor

/-- Total over all ordered samples with replacement. -/
def total (f : Row → ℤ) : ℝ :=
  ∑ x, ∑ y, ∑ z, ∑ u, ∑ v, (f (row G x y z u v) : ℝ)

lemma total_add (f g : Row → ℤ) :
    total G (fun r => f r + g r) = total G f + total G g := by
  simp only [total, Int.cast_add, sum_add_distrib]

lemma total_sub (f g : Row → ℤ) :
    total G (fun r => f r - g r) = total G f - total G g := by
  simp only [total, Int.cast_sub, sum_sub_distrib]

lemma total_swap (f : Row → ℤ) : total G (fun r => f r.swap) = total G f := by
  have he (x y z u v : V) : (row G x y z u v).swap = row G y x z u v := by
    simp only [row, Row.swap, adj_symm G y x]
  simp only [total, he]
  rw [sum_comm]

lemma total_rot (f : Row → ℤ) : total G (fun r => f r.rot) = total G f := by
  have he (x y z u v : V) : (row G x y z u v).rot = row G y z u v x := by
    simp only [row, Row.rot, adj_symm G y x, adj_symm G z x, adj_symm G u x, adj_symm G v x]
  simp only [total, he]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [sum_comm]

lemma total_sq1 (f : One) : 0 ≤ total G (square1 f) := by
  apply sum_nonneg
  intro x _
  let F := fun y z => (f (adj G x y) (adj G x z) (adj G y z) : ℝ)
  have eq : 0 ≤ (∑ y, ∑ z, F y z) * (∑ u, ∑ v, F u v) := mul_self_nonneg _
  simp only [sum_mul] at eq
  simp only [mul_sum, F] at eq
  simpa only [square1, row, Int.cast_mul] using eq

lemma total_sq3 (f : Three) : 0 ≤ total G (square3 f) := by
  apply sum_nonneg; intro x _
  apply sum_nonneg; intro y _
  apply sum_nonneg; intro z _
  let F := fun u => (f (adj G x y) (adj G x z) (adj G y z)
    (adj G x u) (adj G y u) (adj G z u) : ℝ)
  have eq : 0 ≤ (∑ u, F u) * (∑ u, F u) := mul_self_nonneg _
  simp only [sum_mul] at eq
  simp only [mul_sum, F] at eq
  simpa only [square3, row, Int.cast_mul] using eq

lemma total_squares {α : Type} (s : α → Row → ℤ) (hs : ∀ a, 0 ≤ total G (s a))
    (l : List α) : 0 ≤ total G (squares s l) := by
  induction l with
  | nil => simp [squares, total]
  | cons a l ih =>
    change 0 ≤ total G (fun r => s a r + squares s l r)
    rw [total_add]
    exact add_nonneg (hs a) ih

/-- The coloring read from the first three vertices. -/
def side (t : Bool) (x y z u : V) : ℝ :=
  if inside t (adj G x u) (adj G y u) (adj G z u) then 1 else -1

omit [Fintype V] in
lemma side_bounds (t : Bool) (x y z u : V) :
    -1 ≤ side G t x y z u ∧ side G t x y z u ≤ 1 := by
  unfold side
  split <;> norm_num

lemma loss_side (t : Bool) (x y z : V) :
    loss G (side G t x y z) =
      2 * ∑ u, ∑ v, (mono t (row G x y z u v) : ℝ) := by
  classical
  simp only [loss, mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  cases h : inside t (adj G x u) (adj G y u) (adj G z u) <;>
    cases h' : inside t (adj G x v) (adj G y v) (adj G z v) <;>
    by_cases ha : G.Adj u v <;>
    norm_num [side, mono, row, h, h', a, show adj G u v = decide (G.Adj u v) from rfl, ha]

lemma total_cost (k : ℕ) (b : Rule)
    (hk : (Fintype.card V : ℝ)^2 * b.num ≤ 2 * b.den * ((k : ℝ) + 1))
    (hn : ¬ CanDelete G k) : 0 ≤ total G (cost b) := by
  apply sum_nonneg; intro x _
  apply sum_nonneg; intro y _
  apply sum_nonneg; intro z _
  have he : 4 * ((k : ℝ) + 1) ≤ loss G (side G b.take3 x y z) :=
    le_of_not_gt fun hh => hn (canDelete_of_loss_lt G k _ (side_bounds G _ x y z) hh)
  rw [loss_side] at he
  have eq (u v : V) : (cost b (row G x y z u v) : ℝ) =
      (b.weight (adj G x y) (adj G x z) (adj G y z) : ℝ) *
      (b.den * (mono b.take3 (row G x y z u v) : ℝ) - (b.num : ℝ)) := by
    simp only [cost, Int.cast_mul, Int.cast_sub, Int.cast_natCast, row]
  simp only [eq, ← mul_sum, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
  apply mul_nonneg (Nat.cast_nonneg _)
  linarith only [hk, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) b.den)]

lemma total_price (b : Rule)
    (hd : 2 * edges G * b.slope ≤ (Fintype.card V : ℝ)^2 * b.offset) :
    0 ≤ total G (price b) := by
  classical
  have eq (x y z u v : V) : (price b (row G x y z u v) : ℝ) =
      b.offset - a G x y * b.slope := by
    by_cases h : G.Adj x y <;> simp [price, row, adj, a, h]
  simp only [total, eq, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_sub_distrib,
    ← sum_mul, show ∀ x, ∑ y, a G x y = d G x from fun _ => rfl, sum_d]
  apply mul_nonneg (Nat.cast_nonneg _)
  apply mul_nonneg (Nat.cast_nonneg _)
  apply mul_nonneg (Nat.cast_nonneg _)
  linarith only [hd]

lemma total_score (b : Rule) (c : Cert) :
    total G (score b c) = total G (cost b) + total G (price b) +
      total G (squares square1 c.one) + total G (squares square3 c.three) := by
  unfold score
  rw [total_add, total_add, total_add, total_add, total_add, total_sub, total_sub,
    total_swap, total_rot, sub_self, sub_self, add_zero, add_zero]

theorem of_certificate (h : G.CliqueFree 3) (k : ℕ) (b : Rule) (c : Cert)
    (hp : passes b c = true)
    (hk : (Fintype.card V : ℝ)^2 * b.num ≤ 2 * b.den * ((k : ℝ) + 1))
    (hd : 2 * edges G * b.slope ≤ (Fintype.card V : ℝ)^2 * b.offset) :
    CanDelete G k := by
  cases isEmpty_or_nonempty V with
  | inl hV =>
    apply sparse
    have he := sum_d G
    simp at he
    rw [he]; positivity
  | inr hV =>
    by_contra hn
    have neg : total G (score b c) < 0 := by
      have aux (x y z u v : V) : (score b c (row G x y z u v) : ℝ) < 0 := by
        have hl : score b c (row G x y z u v) < 0 :=
          of_decide_eq_true (check_spec _ hp _ (row_ok G h x y z u v))
        exact_mod_cast hl
      unfold total
      repeat' apply sum_neg (fun _ _ => ?_) univ_nonempty
      exact aux _ _ _ _ _
    rw [total_score] at neg
    exact neg.not_ge (add_nonneg (add_nonneg (add_nonneg (total_cost G k b hk hn)
      (total_price G b hd)) (total_squares G square1 (total_sq1 G) c.one))
      (total_squares G square3 (total_sq3 G) c.three))

end
end Erdos23.Five
