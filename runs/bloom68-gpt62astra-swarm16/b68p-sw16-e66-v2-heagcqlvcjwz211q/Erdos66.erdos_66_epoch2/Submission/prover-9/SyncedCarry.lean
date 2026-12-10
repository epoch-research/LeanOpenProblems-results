import FormalConjecturesUtil

/-! # Synchronized carry transfer for an early label digit and a later graph digit

Each cell consists of a low (context/tag) digit and a high (graph) digit. The graph digit's
admissibility can depend arbitrarily on its tag digit. Entire periods are formed by first
concatenating *all* tag digits, then *all* graph digits, both in the same order. To evaluate
actual integer sums one tracks two binary carries through the cells simultaneously; the low
carry's final value is fed as the high carry's starting value.
-/
namespace Erdos66.SyncedCarry
open Finset
noncomputable section
abbrev DPoint := ℕ × ℕ
abbrev State := Fin 2 × Fin 2
abbrev Arr := Matrix State State ℕ

/-- Natural indicator of a proposition. -/
def bit (P : Prop) [Decidable P] : ℕ := if P then 1 else 0

lemma bit_and {P Q : Prop} [Decidable P] [Decidable Q] :
    bit (P ∧ Q) = bit P * bit Q := by by_cases h:P <;> simp [bit,h]

/-- Binary carry indicator for one axis; all digits except `c,e` are naturals. -/
def dig (r n a b : ℕ) (c e : Fin 2) := bit (a+b+(c:ℕ) = n + r*(e:ℕ))

lemma dig_split {r s n m a b : ℕ} (ha : a<r) (hb : b<r) (hn : n<r)
    (a' b' : ℕ) (c e : Fin 2) :
    dig (r*s) (n+r*m) (a+r*a') (b+r*b') c e =
      ∑ i : Fin 2, dig r n a b c i * dig s m a' b' i e := by
  rw [Fin.sum_univ_two]
  have hc := c.isLt
  let H := a'+b'
  let V := m+s*(e:ℕ)
  let U := a+b+(c:ℕ)
  have hu : U < 2*r := by dsimp [U]; omega
  have ident : (a+r*a'+(b+r*b')+(c:ℕ) = n+r*m+(r*s)*(e:ℕ)) ↔
      ((U=n ∧ H=V) ∨ (U=n+r ∧ H+1=V)) := by
    have eq₁ : a+r*a'+(b+r*b')+(c:ℕ)=U+r*H := by dsimp [U,H]; ring
    have eq₂ : n+r*m+(r*s)*(e:ℕ) = n+r*V := by dsimp [V]; ring
    rw [eq₁,eq₂]
    constructor
    · intro h
      have h₀ := congrArg (·%r) h
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hn] at h₀
      by_cases huv : U < r
      · rw [Nat.mod_eq_of_lt huv] at h₀
        left; exact ⟨h₀, Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) (by omega)⟩
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h₀
        right; refine ⟨by omega, Nat.eq_of_mul_eq_mul_left (by omega : 0 < r) ?_⟩
        rw [Nat.mul_succ]; omega
    · rintro (⟨h₀,h₁⟩ | ⟨h₀,h₁⟩)
      · rw [h₀,h₁]
      · rw [h₀,←h₁,Nat.mul_succ]; omega
  have hne : ¬(U=n ∧ U=n+r) := by omega
  simp only [dig, bit, Fin.val_zero, Fin.val_one, Nat.mul_zero, Nat.mul_one, Nat.add_zero,
    ite_mul, one_mul, zero_mul, ← ite_and]
  change (if _ then 1 else 0) = (if U=n ∧ H=V then 1 else 0) + (if U=n+r ∧ H+1=V then 1 else 0)
  simp only [ident]
  split_ifs <;> simp_all

/-- The mixed-radix carry matrix of one paired cell. -/
def kernel (r s n m : ℕ) (A B : Finset DPoint) : Arr := fun c e ↦
  ∑ a∈A, ∑ b∈B, dig r n a.1 b.1 c.1 e.1 * dig s m a.2 b.2 c.2 e.2

/-- Concatenation along both axes simultaneously. -/
def join (r s : ℕ) (A C : Finset DPoint) : Finset DPoint :=
  (A ×ˢ C).image fun z ↦ (z.1.1+r*z.2.1,z.1.2+s*z.2.2)

def Bounded (r s : ℕ) (A : Finset DPoint) := ∀ a∈A, a.1<r ∧ a.2<s

lemma sum_join {R : Type*} [AddCommMonoid R] (f : DPoint → R) {r s : ℕ}
    (hr : 0<r) (hs : 0<s) (A C : Finset DPoint) (hA : Bounded r s A) :
    ∑ z∈join r s A C, f z = ∑ a∈A, ∑ c∈C, f (a.1+r*c.1,a.2+s*c.2) := by
  rw [join, sum_image,sum_product]
  rintro ⟨a,c⟩ h ⟨a',c'⟩ h' eq
  obtain ⟨ha,_⟩ := mem_product.mp h
  obtain ⟨ha',_⟩ := mem_product.mp h'
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
  dsimp at h₁ h₂
  have e₁ := congrArg (·%r) h₁
  have e₂ := congrArg (·%s) h₂
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hA a ha).1,Nat.mod_eq_of_lt (hA a' ha').1] at e₁
  simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hA a ha).2,Nat.mod_eq_of_lt (hA a' ha').2] at e₂
  obtain rfl := Prod.ext e₁ e₂
  have c₁ : c.1=c'.1 := by simpa [hr.ne'] using h₁
  have c₂ : c.2=c'.2 := by simpa [hs.ne'] using h₂
  obtain rfl := Prod.ext c₁ c₂; rfl

lemma kernel_join {r s n m : ℕ} (r' s' n' m' : ℕ) (A B C D : Finset DPoint)
    (hA : Bounded r s A) (hB : Bounded r s B) (hn : n<r) (hm : m<s) :
    kernel (r*r') (s*s') (n+r*n') (m+s*m') (join r s A C) (join r s B D) =
      kernel r s n m A B * kernel r' s' n' m' C D := by
  classical
  ext i e
  rw [Matrix.mul_apply]
  simp only [kernel]
  rw [sum_join _ (by omega) (by omega) _ _ hA]
  simp only [sum_join _ (show 0<r by omega) (show 0<s by omega) B D hB]
  have aux (a : DPoint) (ha : a∈A) (b : DPoint) (hb : b∈B) (c d : DPoint) :
      dig (r*r') (n+r*n') (a.1+r*c.1) (b.1+r*d.1) i.1 e.1 *
        dig (s*s') (m+s*m') (a.2+s*c.2) (b.2+s*d.2) i.2 e.2 =
      ∑ j : State, (dig r n a.1 b.1 i.1 j.1 * dig s m a.2 b.2 i.2 j.2) *
            (dig r' n' c.1 d.1 j.1 e.1 * dig s' m' c.2 d.2 j.2 e.2) := by
    rw [dig_split (hA a ha).1 (hB b hb).1 hn, dig_split (hA a ha).2 (hB b hb).2 hm,
      Fintype.sum_prod_type]
    rw [sum_mul]
    apply sum_congr rfl; intro j _
    rw [mul_sum]
    exact sum_congr rfl (fun _ _ ↦ by ring)
  simp only [sum_mul,mul_sum]
  simp_rw [sum_comm (s:=(univ : Finset State)) (t:=C),
    sum_comm (s:=(univ : Finset State)) (t:=D),
    sum_comm (s:=(univ : Finset State)) (t:=A),
    sum_comm (s:=(univ : Finset State)) (t:=B)]
  rw [sum_comm (s:=A) (t:=C)]
  refine sum_congr rfl (fun c hc ↦ ?_)
  simp_rw [sum_comm (s:=B) (t:=D)]
  rw [sum_comm (s:=A) (t:=D)]
  refine sum_congr rfl (fun d hd ↦ sum_congr rfl (fun a ha ↦ sum_congr rfl (fun b hb ↦ ?_)))
  exact aux a ha b hb c d

/-- One synchronized low/high digit, with possibly different masks on each side. Each mask
is a relation between its operand's low and high digit, e.g., high lies on a graph whose
deterministic curvature/translation labels are read from low. -/
structure Cell where
  r : ℕ
  s : ℕ
  n : ℕ
  m : ℕ
  A : Finset DPoint
  B : Finset DPoint
  hA : Bounded r s A
  hB : Bounded r s B
  hn : n < r
  hm : m < s

namespace Cell

def lowSize (L : List Cell) := (L.map Cell.r).prod

def highSize (L : List Cell) := (L.map Cell.s).prod

def lowValue (L : List Cell) := L.foldr (fun d n => d.n+d.r*n) 0

def highValue (L : List Cell) := L.foldr (fun d m => d.m+d.s*m) 0

def leftSet (L : List Cell) := L.foldr (fun d A => join d.r d.s d.A A) {(0,0)}

def rightSet (L : List Cell) := L.foldr (fun d B => join d.r d.s d.B B) {(0,0)}

def transfer (d : Cell) := kernel d.r d.s d.n d.m d.A d.B

lemma radix_lt {a b r s : ℕ} (ha : a<r) (hb : b<s) : a+r*b < r*s := calc
  _ < r+r*b := by omega
  _ = r*(b+1) := by ring
  _ ≤ _ := Nat.mul_le_mul_left _ hb

lemma bounded_join {r s R S : ℕ} {A B : Finset DPoint} (ha : Bounded r s A)
    (hb : Bounded R S B) : Bounded (r*R) (s*S) (join r s A B) := by
  rintro z hz
  obtain ⟨⟨a,b⟩,hp,rfl⟩ := mem_image.mp hz
  obtain ⟨ha',hb'⟩ := mem_product.mp hp
  exact ⟨radix_lt (ha a ha').1 (hb b hb').1, radix_lt (ha a ha').2 (hb b hb').2⟩

lemma bounds (L : List Cell) : Bounded (lowSize L) (highSize L) (leftSet L) ∧
    Bounded (lowSize L) (highSize L) (rightSet L) ∧ lowValue L < lowSize L ∧
    highValue L < highSize L := by
  induction L with
  | nil => simp [Bounded,lowSize, highSize, leftSet,rightSet,lowValue,highValue]
  | cons d l ih =>
    exact ⟨bounded_join d.hA ih.1, bounded_join d.hB ih.2.1, radix_lt d.hn ih.2.2.1,
      radix_lt d.hm ih.2.2.2⟩

/-- Total paired-cell kernel is the ordinary product of the four-state digit transfers. -/
theorem kernel_product (L : List Cell) :
    kernel (lowSize L) (highSize L) (lowValue L) (highValue L) (leftSet L) (rightSet L) =
      (L.map transfer).prod := by
  induction L with
  | nil =>
    ext i j
    simp only [lowSize,highSize,lowValue,highValue,leftSet,rightSet,List.map_nil,List.prod_nil,
      List.foldr_nil,kernel,sum_singleton,dig,bit,zero_add,one_mul,Nat.add_zero,Matrix.one_apply]
    cases i with | mk i₁ i₂ => cases j with | mk j₁ j₂ =>
      fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;> rfl
  | cons d l ih =>
    simp only [lowSize,highSize,lowValue,highValue,leftSet,rightSet,List.map_cons,List.prod_cons,List.foldr_cons]
    rw [kernel_join _ _ _ _ _ _ _ _ d.hA d.hB d.hn d.hm]
    exact congrArg (d.transfer * ·) ih

/-- Cyclic count on the ordinary integer encoding using the *entire* low coordinate first,
then the entire high coordinate. -/
def circle (L : List Cell) :=
  ∑ a∈leftSet L, ∑ b∈rightSet L, bit (((a.1+lowSize L*a.2)+(b.1+lowSize L*b.2)) %
    (lowSize L*highSize L) = lowValue L + lowSize L*highValue L)

lemma two_carries {r s n m x y x' y' : ℕ} (hx : x<r) (hy : y<s) (hx' : x'<r)
    (hy' : y'<s) (hn : n<r) (hm : m<s) :
    bit (((x+r*y)+(x'+r*y')) % (r*s) = n+r*m) =
       ∑ c : Fin 2, ∑ e : Fin 2, dig r n x x' 0 c * dig s m y y' c e := by
  have htot : (x+r*y)+(x'+r*y') < 2*(r*s) := by
    have := radix_lt hx hy; have := radix_lt hx' hy'; omega
  have hval := radix_lt hn hm
  let u := (x+r*y)+(x'+r*y')
  let v := n+r*m
  let z := r*s
  have hmod : u%z=v ↔ u=v ∨ u=v+z := by
    by_cases h : u<z
    · rw [Nat.mod_eq_of_lt h]; omega
    · have hz : u-z < z := by change u < 2*z at htot; omega
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt hz]; omega
  have hU : bit (u%z=v) = ∑ e : Fin 2, dig z v (x+r*y) (x'+r*y') 0 e := by
    rw [Fin.sum_univ_two]; simp only [dig,bit,Fin.val_zero,Fin.val_one,Nat.mul_zero,Nat.mul_one,Nat.add_zero,hmod]
    change (if _ then 1 else 0) = (if u=v then 1 else 0) + (if u=v+z then 1 else 0)
    have hz : 0 < z := Nat.mul_pos (by omega) (by omega)
    split_ifs <;> omega
  change bit (u%z=v) = _
  rw [hU,sum_comm]
  exact sum_congr rfl (fun e _ ↦ dig_split hx hx' hn y y' 0 e)

/-- The full-period sum is read off the carry product by feeding the final low carry `c`
into the initial high carry, and summing over the final high carry `e`. -/
theorem circle_eq (L : List Cell) :
    circle L = ∑ c : Fin 2, ∑ e : Fin 2, (L.map transfer).prod (0,c) (c,e) := by
  rw [← kernel_product, circle]
  simp only [kernel]
  simp_rw [sum_comm (s:=(univ : Finset (Fin 2))) (t:=leftSet L),
      sum_comm (s:=(univ : Finset (Fin 2))) (t:=rightSet L)]
  refine sum_congr rfl (fun a ha ↦ sum_congr rfl (fun b hb ↦ ?_))
  obtain ⟨hA,hB,hn,hm⟩ := bounds L
  exact two_carries (hA _ ha).1 (hA _ ha).2 (hB _ hb).1 (hB _ hb).2 hn hm

end Cell
end
end Erdos66.SyncedCarry

namespace Erdos66.SyncedCarry
open Finset Matrix
noncomputable section
abbrev RA := Matrix State State ℝ
abbrev Base := Matrix (Fin 2) (Fin 2) ℝ

/-- Sum over all final high carries with both low endpoints prescribed. -/
def part (A : RA) (c e i : Fin 2) : ℝ := ∑ j, A (c,i) (e,j)

lemma part_mul (A B : RA) (c e i : Fin 2) :
    part (A*B) c e i = ∑ d : Fin 2, ∑ j : Fin 2, A (c,i) (d,j) * part B d e j := by
  simp only [part, Matrix.mul_apply, Fintype.sum_prod_type, mul_sum]
  conv_lhs => rw [sum_comm]; arg 2; intro d; rw [sum_comm]

lemma part_one (c e i : Fin 2) : part 1 c e i = (1:Base) c e := by
  simp only [part, Matrix.one_apply,Prod.mk.injEq,Fin.sum_univ_two]
  fin_cases i <;> by_cases h : c=e <;> simp [h]

lemma upper_mul {A B : RA} {F G : Base} (hA : ∀c e, 0≤A c e) (hG : ∀c e, 0 ≤ G c e)
    (hAF : ∀ c e i, part A c e i ≤ F c e) (hBG : ∀ c e i, part B c e i ≤ G c e)
    (c e i : Fin 2) : part (A*B) c e i ≤ (F*G) c e := by
  rw [part_mul, Matrix.mul_apply]
  refine sum_le_sum (fun d _ ↦ ?_)
  calc
    _ ≤ ∑ j : Fin 2, A (c,i) (d,j) * G d e := sum_le_sum (fun j _ ↦
      mul_le_mul_of_nonneg_left (hBG d e j) (hA ..))
    _ = part A c d i * G d e := (sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (hAF c d i) (hG d e)

lemma lower_mul {A B : RA} {F G : Base} (hA : ∀c e, 0≤A c e) (hG : ∀c e, 0 ≤ G c e)
    (hAF : ∀ c e i, F c e ≤ part A c e i) (hBG : ∀ c e i, G c e ≤ part B c e i)
    (c e i : Fin 2) : (F*G) c e ≤ part (A*B) c e i := by
  rw [part_mul, Matrix.mul_apply]
  refine sum_le_sum (fun d _ ↦ ?_)
  calc
    _ ≤ part A c d i * G d e := mul_le_mul_of_nonneg_right (hAF c d i) (hG d e)
    _ = ∑ j : Fin 2, A (c,i) (d,j) * G d e := sum_mul ..
    _ ≤ _ := sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hBG d e j) (hA ..)

lemma mat_nonneg_mul {α : Type*} [Fintype α] {A B : Matrix α α ℝ}
    (hA : ∀ c e, 0 ≤ A c e) (hB : ∀ c e, 0 ≤ B c e) : ∀c e, 0 ≤ (A*B) c e :=
  fun c e ↦ sum_nonneg fun d _ ↦ mul_nonneg (hA c d) (hB d e)

lemma mat_nonneg_one {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ c e : α, 0 ≤ (1: Matrix α α ℝ) c e := by
  intro c e; rw [Matrix.one_apply]; split <;> simp

/-- A double carry transfer with the low-state kernel `P` row stochastic. Summed over high
outcomes, its kernel is between `a*P` and `b*P` up to per-entry absolute error `err`, which
can come from the two incomplete tag cycles at the raw digit's carry cut. -/
structure Comparison where
  A : RA
  P : Base
  a : ℝ
  b : ℝ
  err : ℝ
  hA : ∀ c e, 0 ≤ A c e
  hP : ∀ c e, 0 ≤ P c e
  rows : ∀ c, ∑ e, P c e = 1
  ha : 0 ≤ a
  hb : 0 ≤ b
  herr : 0 ≤ err
  below : ∀ c e i, a * P c e - err ≤ part A c e i
  above : ∀ c e i, part A c e i ≤ b * P c e + err

namespace Comparison

def lo (K : Comparison) := max 0 (K.a-2*K.err)
def hi (K : Comparison) := K.b+2*K.err

def lb (K : Comparison) : Base := fun c e ↦ max 0 (K.a*K.P c e-K.err)
def ub (K : Comparison) : Base := fun c e ↦ K.b*K.P c e+K.err

lemma nonneg_lb (K : Comparison) : ∀c e, 0 ≤ K.lb c e := fun _ _ ↦ le_max_left ..
lemma nonneg_ub (K : Comparison) : ∀c e, 0 ≤ K.ub c e :=
  fun c e ↦ add_nonneg (mul_nonneg K.hb (K.hP c e)) K.herr

lemma row_lb (K : Comparison) (c : Fin 2) : K.lo ≤ ∑ e, K.lb c e := by
  apply max_le
  · exact sum_nonneg fun e _ ↦ nonneg_lb ..
  · calc
      _ = ∑ e : Fin 2, (K.a*K.P c e - K.err) := by simp [sum_sub_distrib,← mul_sum,K.rows]
      _ ≤ _ := sum_le_sum (fun _ _ ↦ le_max_right ..)

lemma row_ub (K : Comparison) (c : Fin 2) : ∑ e, K.ub c e ≤ K.hi := by
  simp [ub,hi,sum_add_distrib,← mul_sum,K.rows]

lemma part_lb (K : Comparison) (c e i : Fin 2) : K.lb c e ≤ part K.A c e i :=
  max_le (sum_nonneg (fun _ _ ↦ K.hA ..)) (K.below ..)

lemma part_ub (K : Comparison) (c e i : Fin 2) : part K.A c e i ≤ K.ub c e := K.above ..

lemma list_bounds (L : List Comparison) :
    (∀ c e, 0 ≤ (L.map lb).prod c e ∧ 0 ≤ (L.map ub).prod c e) ∧
    (∀ c e i, (L.map lb).prod c e ≤ part (L.map A).prod c e i ∧
      part (L.map A).prod c e i ≤ (L.map ub).prod c e) ∧
    (∀ c, (L.map lo).prod ≤ ∑ e, (L.map lb).prod c e) ∧
    (∀ c, ∑ e, (L.map ub).prod c e ≤ (L.map hi).prod) := by
  induction L with
  | nil => simp [part_one, Matrix.one_apply]
  | cons d l ih =>
    obtain ⟨hpos,hcmp,hrow₀,hrow₁⟩ := ih
    simp only [List.map_cons, List.prod_cons]
    refine ⟨fun c e ↦ ⟨mat_nonneg_mul d.nonneg_lb (fun c e ↦ (hpos c e).1) _ _,
      mat_nonneg_mul d.nonneg_ub (fun c e ↦ (hpos c e).2) _ _⟩, ?_, ?_, ?_⟩
    · intro c e i
      exact ⟨lower_mul d.hA (fun c e ↦ (hpos c e).1) d.part_lb (fun c e i ↦ (hcmp c e i).1) ..,
        upper_mul d.hA (fun c e ↦ (hpos c e).2) d.part_ub (fun c e i ↦ (hcmp c e i).2) ..⟩
    · intro c
      simp only [Matrix.mul_apply]
      rw [sum_comm]
      have hp : 0 ≤ (l.map lo).prod := List.prod_nonneg (by simp [lo])
      calc
        _ ≤ (∑ i, d.lb c i)*(l.map lo).prod := mul_le_mul_of_nonneg_right (d.row_lb c) hp
        _ = ∑ i, d.lb c i * (l.map lo).prod := sum_mul ..
        _ ≤ _ := sum_le_sum (fun i _ ↦ by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (hrow₀ i) (d.nonneg_lb c i))
    · intro c
      simp only [Matrix.mul_apply]
      rw [sum_comm]
      have hp : 0 ≤ (l.map hi).prod := List.prod_nonneg (by
        intro z hz; rcases List.mem_map.mp hz with ⟨b,_,rfl⟩; exact add_nonneg b.hb (by positivity [b.herr]))
      calc
        _ ≤ ∑ i, d.ub c i * (l.map hi).prod := sum_le_sum (fun i _ ↦ by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (hrow₁ i) (d.nonneg_ub c i))
        _ = (∑ i, d.ub c i)*(l.map hi).prod := (sum_mul ..).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right (d.row_ub c) hp

/-- Feedback trace for the full-period convolution has multiplicative bounds, even though raw
and graphical digits have been interleaved in the order of summation. -/
theorem period_bounds (L : List Comparison) :
    (L.map lo).prod ≤ ∑ c : Fin 2, part (L.map A).prod 0 c c ∧
    ∑ c : Fin 2, part (L.map A).prod 0 c c ≤ (L.map hi).prod := by
  obtain ⟨_,hc,hl,hh⟩ := list_bounds L
  exact ⟨(hl 0).trans (sum_le_sum (fun c _ ↦ (hc 0 c c).1)),
    (sum_le_sum (fun c _ ↦ (hc 0 c c).2)).trans (hh 0)⟩

end Comparison
end
end Erdos66.SyncedCarry

namespace Erdos66.SyncedCarry
open Finset Matrix
noncomputable section

/-- Pair each raw input `u` with its allowed set `H u` of graphical digit values. -/
def tagged (r : ℕ) (H : ℕ → Finset ℕ) : Finset DPoint :=
  (range r).biUnion fun u ↦ (H u).image (u, ·)

lemma mem_tagged {r u v : ℕ} {H : ℕ → Finset ℕ} : (u,v)∈tagged r H ↔ u<r ∧ v∈H u := by
  simp [tagged]

lemma sum_tagged {M : Type*} [AddCommMonoid M] (r : ℕ) (H : ℕ → Finset ℕ) (f : DPoint → M) :
    ∑ z∈tagged r H, f z = ∑ u∈range r, ∑ v∈H u, f (u,v) := by
  unfold tagged
  rw [sum_biUnion]
  · refine sum_congr rfl (fun i hi ↦ ?_)
    rw [sum_image]
    intro a _ b _ h; exact congrArg Prod.snd h
  · intro a _ b _ hab
    rw [Function.onFun,disjoint_left]
    rintro z hz hz'; obtain ⟨i,_,rfl⟩ := mem_image.mp hz; obtain ⟨j,_,h⟩ := mem_image.mp hz'
    exact hab ((congrArg Prod.fst h).symm)

def lowClip (r n : ℕ) (c e : Fin 2) :=
  if e=0 then Ico 0 (n+1-c.val) else Ico (n+1-c.val) r

def partner (r n : ℕ) (c e : Fin 2) (u : ℕ) := n+r*e.val-c.val-u

lemma clip_pair {r n u v : ℕ} (hn : n<r) (c e : Fin 2) :
    (u<r ∧ v<r ∧ u+v+c.val=n+r*e.val) ↔ u∈lowClip r n c e ∧ v=partner r n c e u := by
  fin_cases c <;> fin_cases e <;> simp [lowClip,partner] <;> omega

/-- An identity valid for any paired masks, including the sum conditional on the outgoing
high carry. The range of the raw digit becomes a single contiguous interval and the partner
is its complement. -/
lemma kernel_tagged {r s n m : ℕ} (hn : n<r) (A B : ℕ → Finset ℕ) (c e i j : Fin 2) :
    kernel r s n m (tagged r A) (tagged r B) (c,i) (e,j) =
      ∑ u∈lowClip r n c e, ∑ a∈A u, ∑ b∈B (partner r n c e u), dig s m a b i j := by
  unfold kernel
  rw [sum_tagged]
  simp only [sum_tagged]
  simp_rw [sum_comm (s:=A _) (t:=range r)]
  have hh : lowClip r n c e ⊆ range r := by
    intro u hu; fin_cases e <;> simp [lowClip] at hu ⊢ <;> omega
  symm
  calc
    _ = ∑ u∈range r, if u∈lowClip r n c e then
        ∑ a∈A u, ∑ b∈B (partner r n c e u), dig s m a b i j else 0 := by
      rw [← sum_filter]
      congr 1; ext u; simp only [mem_filter]; exact ⟨fun hu ↦ ⟨hh hu,hu⟩, And.right⟩
    _ = _ := by
      refine sum_congr rfl (fun u hu ↦ ?_)
      rw [mem_range] at hu
      let F v := ∑ a∈A u, ∑ b∈B v, dig s m a b i j
      have hv (v : ℕ) (hv' : v∈range r) : dig r n u v c e =
          bit (u∈lowClip r n c e ∧ v=partner r n c e u) := by
        rw [dig, bit, bit]; simp [← clip_pair hn,hu,mem_range.mp hv']
      have eq₀ : (∑ v∈range r, ∑ a∈A u, ∑ b∈B v, dig r n u v c e * dig s m a b i j) =
          ∑ v∈range r, if u∈lowClip r n c e ∧ v=partner r n c e u then F v else 0 := by
        refine sum_congr rfl (fun v hv' ↦ ?_)
        rw [hv v hv']; simp only [bit, ite_mul, one_mul, zero_mul, sum_ite_irrel,sum_const_zero]
        rfl
      rw [eq₀]
      split_ifs with h
      · have hb := (clip_pair hn c e (u:=u) (v:=partner r n c e u)).mpr ⟨h,rfl⟩
        simp [F,h, hb.2.1]
      · simp [h]

/-- Cast a count transfer to a matrix over ℝ and scale it by a constant. -/
def normT (z : ℝ) (X : Arr) : RA := z • X.map (Nat.castRingHom ℝ)

lemma normT_apply (z : ℝ) (X : Arr) (i j : State) : normT z X i j = z * (X i j:ℝ) := rfl

lemma normT_mul (z t : ℝ) (X Y : Arr) : normT z X * normT t Y = normT (z*t) (X*Y) := by
  rw [normT, normT, normT, Matrix.map_mul, Matrix.smul_mul, Matrix.mul_smul, mul_smul]

/-- Bundle a specific synchronized digit and the scaling that converts its natural counts
into a comparison kernel. -/
structure Prepared where
  d : Cell
  norm : ℝ
  model : Comparison
  align : model.A = normT norm d.transfer

namespace Prepared

lemma prod_norm (L : List Prepared) :
    (L.map (Comparison.A ∘ model)).prod =
      normT (L.map norm).prod (L.map (Cell.transfer ∘ d)).prod := by
  induction L with
  | nil => simp [normT, Matrix.map_one]
  | cons f L ih => simp only [List.map_cons, List.prod_cons, Function.comp_apply, f.align, ih, normT_mul]

/-- A full-period normalized convolution estimate in terms of its local tagged-cell
certificates. No restriction on how many unconstrained/raw cells are present. -/
theorem bounds (L : List Prepared) :
    (L.map (Comparison.lo ∘ model)).prod ≤ (L.map norm).prod * Cell.circle (L.map d) ∧
    (L.map norm).prod * Cell.circle (L.map d) ≤ (L.map (Comparison.hi ∘ model)).prod := by
  have h := Comparison.period_bounds (L.map model)
  simp only [List.map_map, prod_norm, part, normT_apply] at h
  rw [Cell.circle_eq]
  push_cast
  simpa only [List.map_map, mul_sum] using h

end Prepared
end
end Erdos66.SyncedCarry
