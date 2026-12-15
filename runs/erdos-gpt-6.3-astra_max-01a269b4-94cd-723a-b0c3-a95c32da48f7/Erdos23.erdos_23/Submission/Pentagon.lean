import Submission.Neighborhoods
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-! # A deletion criterion for approximate pentagon labelings

For a labeling, charge each edge whose labels are not consecutive to one of its endpoints.
If there are at least twenty missing consecutive pairs per charged edge, an alternating cut
meets the sharp budget. There is no regularity condition on the host graph here.
-/
open SimpleGraph Finset
namespace Erdos23.Pentagon
noncomputable section

open scoped Classical in
def ind (p : Prop) : ℝ := if p then 1 else 0

@[simp] lemma yes {p : Prop} (hp : p) : ind p = 1 := by simp [ind,hp]
@[simp] lemma no {p : Prop} (hp : ¬p) : ind p = 0 := by simp [ind,hp]
lemma zero_ind (p : Prop) : 0 ≤ ind p := by unfold ind; split <;> norm_num
lemma ind_one (p : Prop) : ind p ≤ 1 := by unfold ind; split <;> norm_num

abbrev I := Fin 5

def link (i j : I) : Prop := j = i+1 ∨ i = j+1
lemma symm {i j : I} : link i j → link j i := Or.symm
lemma add4 (i : I) : i = (i+4)+1 := by revert i; decide
lemma add14 (i : I) : i = (i+1)+4 := by revert i; decide
lemma alt : ∀ i j : I, link i j ↔ j = i+1 ∨ j = i+4 := by unfold link; decide
lemma coincide : ∀ i j : I, ¬ link i j → ∃ k, link i k ∧ link j k := by
  unfold link; decide

variable {V : Type} [Fintype V] (G : SimpleGraph V)

def sz (S : V → Prop) : ℝ := ∑ x, ind (S x)

def near (x : V) (S : V → Prop) : ℝ := ∑ y, a G x y * ind (S y)

lemma sz_nonneg (S : V → Prop) : 0 ≤ sz S := sum_nonneg fun _ _ => zero_ind _

omit [Fintype V] in
lemma a_le (x y : V) : a G x y ≤ 1 := by unfold a; split <;> norm_num

lemma near_nonneg (x : V) (S : V → Prop) : 0 ≤ near G x S :=
  sum_nonneg fun y _ => mul_nonneg (a_nonneg G x y) (zero_ind _)

lemma near_le (x : V) (S : V → Prop) : near G x S ≤ sz S :=
  sum_le_sum fun y _ => mul_le_of_le_one_left (zero_ind _) (a_le G x y)

lemma near_pair (h : G.CliqueFree 3) {x y : V} (he : G.Adj x y) (S : V → Prop) :
    near G x S + near G y S ≤ sz S := by
  unfold near sz
  rw [← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  rw [← add_mul]
  apply mul_le_of_le_one_left (zero_ind _)
  have hh := triangle G h x y z
  by_cases hx : G.Adj x z
  · have hy : ¬G.Adj y z := by intro hy; simp [a,he,hx,hy] at hh
    simp [a,hx,hy]
  · simp only [show a G x z = 0 by simp [a,hx], zero_add]; exact a_le G y z

def cls (f : V → I) (i : I) (x : V) := f x = i

lemma sum_cls (f : V → I) : ∑ i, sz (cls f i) = (Fintype.card V : ℝ) := by
  classical
  unfold sz cls
  rw [sum_comm]
  have he (y : V) : ∑ i, ind (f y = i) = 1 := by
    rw [sum_eq_single (f y)]
    · simp
    · exact fun i _ hn => no (Ne.symm hn)
    · simp
  simp only [he,sum_const,card_univ,nsmul_eq_mul,mul_one]

def part (f : V → I) (x y : V) (i : I) :=
  ind (f x = i) * ind (f y = i+1)

def miss (f : V → I) (i : I) := ∑ x, ∑ y, (1-a G x y) * part f x y i

lemma sum_part (f : V → I) (i : I) :
    ∑ x, ∑ y, part f x y i = sz (cls f i) * sz (cls f (i+1)) := by
  simp only [part, sz, cls, ← mul_sum, ← sum_mul]

lemma miss_nonneg (f : V → I) (i : I) : 0 ≤ miss G f i := by
  unfold miss part
  exact sum_nonneg fun x _ => sum_nonneg fun y _ =>
    mul_nonneg (sub_nonneg.mpr (a_le G x y)) (mul_nonneg (zero_ind _) (zero_ind _))

omit [Fintype V] in
lemma oriented (f : V → I) (x y : V) :
    ∑ i, part f x y i = ind (f y = f x + 1) := by
  classical
  rw [sum_eq_single (f x)]
  · simp [part]
  · intro i _ hn; simp [part,Ne.symm hn]
  · simp

lemma miss_total (f : V → I) :
    ∑ x, ∑ y, (1-a G x y) * ind (link (f x) (f y)) = 2 * ∑ i, miss G f i := by
  have hd (x y : V) : ind (link (f x) (f y)) =
      (∑ i, part f x y i) + (∑ i, part f y x i) := by
    rw [oriented,oriented]
    have ne : ∀ i j : I, j = i+1 → ¬ i = j+1 := by decide
    by_cases h : f y = f x + 1
    · rw [no (ne _ _ h)]; simp [link,h]
    · simp [link,h]
  simp only [hd,mul_add,sum_add_distrib]
  conv_lhs => rhs; rw [sum_comm]
  have eq : (∑ y, ∑ x, (1-a G x y) * ∑ i, part f y x i) =
      ∑ y, ∑ x, (1-a G y x) * ∑ i, part f y x i := by
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    rw [a_symm G x y]
  rw [eq,← two_mul]
  congr 1
  unfold miss
  rw [sum_comm (s := (univ : Finset I))]
  exact sum_congr rfl fun x _ => by rw [sum_comm]; simp only [← mul_sum]

/-- The two consecutive labels `i` and `i+1` receive the same sign. -/
def blue (i j : I) : Prop := j=i+2 ∨ j=i+4

def sign (i j : I) : ℝ := 1 - 2 * ind (blue i j)

lemma blue_spec : ∀ i j k : I, link j k → (blue i j ↔ blue i k) →
    (j=i ∧ k=i+1) ∨ (k=i ∧ j=i+1) := by unfold link blue; decide +kernel

lemma sign_bnd (i j : I) : -1 ≤ sign i j ∧ sign i j ≤ 1 := by
  unfold sign
  constructor <;> linarith only [zero_ind (blue i j), ind_one (blue i j)]

lemma sign_split (i j k : I) (h : ¬(blue i j ↔ blue i k)) :
    1 + sign i j * sign i k = 0 := by
  by_cases hj : blue i j <;> by_cases hk : blue i k <;>
    norm_num [hj,hk,sign] at *

lemma sign_le (i j k : I) : 1 + sign i j * sign i k ≤ 2 := by
  by_cases hj : blue i j <;> by_cases hk : blue i k <;> norm_num [hj,hk,sign]

section
variable (f : V → I) (u : V → V → ℝ)

lemma estimate (hu : ∀ x y, 0 ≤ u x y)
    (hcov : ∀ x y, ¬link (f x) (f y) → a G x y ≤ u x y + u y x) (i : I) :
    loss G (fun x => sign i (f x)) ≤
      4 * ((∑ x, ∑ y, u x y) + sz (cls f i) * sz (cls f (i+1)) - miss G f i) := by
  let b (x y : V) := a G x y * part f x y i + u x y
  have bn (x y : V) : 0 ≤ a G x y * part f x y i :=
    mul_nonneg (a_nonneg G x y) (mul_nonneg (zero_ind _) (zero_ind _))
  have est (x y : V) : a G x y * (1 + sign i (f x) * sign i (f y)) ≤ 2*(b x y + b y x) := by
    unfold b
    have hh := mul_le_mul_of_nonneg_left (sign_le i (f x) (f y)) (a_nonneg G x y)
    by_cases hl : link (f x) (f y)
    · by_cases he : blue i (f x) ↔ blue i (f y)
      · rcases blue_spec _ _ _ hl he with he | he
        · have ep : part f x y i = 1 := by simp [part,he.1,he.2]
          rw [ep]
          linarith only [hh,bn y x,hu x y,hu y x]
        · have ep : part f y x i = 1 := by simp [part,he.1,he.2]
          rw [ep,a_symm G y x]
          linarith only [hh,bn x y,hu x y,hu y x]
      · rw [sign_split i _ _ he]
        linarith only [bn x y,bn y x,hu x y,hu y x]
    · linarith only [hh,hcov x y hl,bn x y,bn y x]
  have hz := sum_le_sum (s := (univ : Finset V)) fun x _ =>
    sum_le_sum (s := (univ : Finset V)) fun y _ => est x y
  simp only [← mul_sum,sum_add_distrib] at hz
  rw [sum_comm (f := fun x y => b y x)] at hz
  simp only [b,sum_add_distrib] at hz
  rw [←sum_part]
  simp only [miss,sub_mul,one_mul,sum_sub_distrib,loss]
  linarith only [hz]

lemma scalar {n x W T z : ℝ} (_hn : 0 ≤ n) (hx : 0 ≤ x) (hx' : x ≤ 5*n)
    (hw : 0 ≤ W) (ht : 0 ≤ T) (hz : 4*z ≤ x^2)
    (h : n^2 < W + z - T) : T/2 - 2*W < n*(x-2*n) := by
  have h0 : 4*(T-W) < (x+2*n)*(x-2*n) := by linarith only [hz,h]
  rcases le_total x (2*n) with h1|h1
  · have h2 := mul_nonpos_of_nonneg_of_nonpos hx (sub_nonpos.mpr h1)
    linarith only [ht,h0,h2]
  · have h2 := mul_le_mul_of_nonneg_right hx' (sub_nonneg.mpr h1)
    linarith only [hw,ht,h0,h2]

/-- An approximate homomorphism to a pentagon suffices if the charged errors
are small compared with the total missing consecutive density. -/
theorem of_label (n : ℕ) (hv : Fintype.card V = 5*n)
    (hu : ∀ x y, 0 ≤ u x y)
    (hcov : ∀ x y, ¬link (f x) (f y) → a G x y ≤ u x y + u y x)
    (hpay : 40 * (∑ x, ∑ y, u x y) ≤
      ∑ x, ∑ y, (1-a G x y) * ind (link (f x) (f y))) : CanDelete G (n^2) := by
  by_contra hb
  let W := ∑ x, ∑ y, u x y
  let w (i : I) := sz (cls f i)
  have hw (i : I) : 0 ≤ w i := sz_nonneg _
  have hs : ∑ i, w i = 5*(n : ℝ) := by unfold w; rw [sum_cls,hv]; push_cast; rfl
  have hs' : ∑ i, w (i+1) = ∑ i, w i :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ fun _ => rfl
  have hi (i : I) : miss G f i/2 - 2*W < (n:ℝ)*((w i + w (i+1))-2*n) := by
    have hbound : w i + w (i+1) ≤ 5*(n:ℝ) := by
      rw [← hs]
      have he := sum_le_sum (s := (univ : Finset V)) (f := fun x =>
        ind (f x = i) + ind (f x = i+1)) (g := fun _ => (1:ℝ)) fun x _ => by
          have hn : ∀ j : I, j ≠ j+1 := by decide
          by_cases hx : f x = i
          · rw [yes hx,no (show f x ≠ i+1 from hx ▸ hn _),add_zero]
          · rw [no hx,zero_add]; exact ind_one _
      simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
      unfold w; rw [sum_cls]; exact he
    apply scalar (z:=w i * w (i+1)) (by positivity) (add_nonneg (hw _) (hw _)) hbound
      (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hu _ _) (miss_nonneg G f i)
      (by nlinarith only [sq_nonneg (w i - w (i+1))])
    by_contra! hh
    apply hb
    apply canDelete_of_loss G _ _ (fun x => sign_bnd i (f x))
    have ee := estimate G f u hu hcov i
    push_cast
    unfold w at hh
    linarith only [ee,hh]
  have all := sum_lt_sum_of_nonempty (s := univ) univ_nonempty fun i _ => hi i
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,div_eq_mul_inv,←sum_mul, sum_const,
    card_univ,nsmul_eq_mul] at all
  rw [hs',hs] at all
  rw [miss_total] at hpay
  norm_num [I] at all
  unfold W at all
  linarith only [hpay,all]

end
end
end Erdos23.Pentagon
