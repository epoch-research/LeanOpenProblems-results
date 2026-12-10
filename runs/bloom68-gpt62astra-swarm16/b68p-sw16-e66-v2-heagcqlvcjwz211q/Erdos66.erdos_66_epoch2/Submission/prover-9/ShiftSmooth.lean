import Submission.OrdinaryRoots
import Submission.ShiftIndex
import Submission.GridDiscrepancy
/-! # Translation averages for the ordinary two-digit kernel -/
namespace Erdos66.ShiftSmooth
open Finset
noncomputable section

/-- Probability of the cutoff test on a uniform first digit, for outgoing carry `e`. -/
def ratio (p w : ℕ) (e : Fin 2) : ℝ := if e=0 then (w:ℝ)/p else 1-(w:ℝ)/p

lemma ratio_mem {p w : ℕ} (hp : 0<p) (hw : w ≤ p) (e : Fin 2) :
    0 ≤ ratio p w e ∧ ratio p w e ≤ 1 := by
  have hz : 0 ≤ (w:ℝ)/p := by positivity
  have ht : (w:ℝ)/p ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hw)
  unfold ratio; split <;> constructor <;> linarith

lemma ratio_sum (p w : ℕ) : ∑ e : Fin 2, ratio p w e = 1 := by simp [Fin.sum_univ_two, ratio]

/-- Number of `l` passing the digit cutoff among first shift indices on the `k`th diagonal. -/
def clipped (p D J k w : ℕ) (e : Fin 2) (x : ZMod p) : ℝ :=
  ∑ l ∈ shiftRange J k, cut p D l w e x

lemma clipped_mem (p D J k w : ℕ) (e : Fin 2) (x : ZMod p) :
    0 ≤ clipped p D J k w e x ∧ clipped p D J k w e x ≤ (shiftRange J k).card := by
  unfold clipped cut
  constructor
  · positivity
  · exact (sum_le_sum (g:=fun _ ↦ (1:ℝ)) (fun i _ ↦ by split <;> norm_num)).trans_eq (by simp)

lemma clipped_close {p L w : ℕ} (hL : 0<L) (hp : 2*L^2 ≤ p) (hw : w ≤ p)
    (x : ZMod p) (k : ℕ) (e : Fin 2) :
    |clipped p (p/L) (L^2) k w e x - ((shiftRange (L^2) k).card:ℝ)*ratio p w e| ≤ 5*(L:ℝ) := by
  let a := k+1-L^2
  let b := min (L^2) (k+1)
  let n := b-a
  have he : shiftRange (L^2) k = Ico a b := shiftRange_eq_Ico ..
  have hn : n = (shiftRange (L^2) k).card := by simp [he,n]
  have h0 : |clipped p (p/L) (L^2) k w 0 x - (n:ℝ)*((w:ℝ)/p)| ≤ 5*(L:ℝ) := by
    simpa only [clipped, cut, iff_true, shiftVal, he, sum_Ico_eq_sum_range, ← Finset.sum_boole,
      Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, mul_div_assoc] using
      grid_discrepancy p L x.val a n w hL hp (hn ▸ card_shiftRange_le ..) hw
  fin_cases e
  · simpa [ratio,← hn] using h0
  · have htot : clipped p (p/L) (L^2) k w 0 x + clipped p (p/L) (L^2) k w 1 x = n := by
      unfold clipped
      rw [←sum_add_distrib,hn]
      calc _ = ∑ _l ∈ shiftRange (L^2) k, (1:ℝ) := by
             apply sum_congr rfl; intro l _
             by_cases h : shiftVal p (p/L) l x < w <;> simp [cut,h]
           _ = _ := by simp
    change |clipped p (p/L) (L^2) k w 1 x - _ * ratio p w 1| ≤ _
    rw [show clipped p (p/L) (L^2) k w 1 x = n-clipped p (p/L) (L^2) k w 0 x by linarith, ← hn]
    simp only [ratio, if_neg (show (1:Fin 2) ≠ 0 by decide)]
    rw [show (n:ℝ) - clipped p (p/L) (L^2) k w 0 x - n*(1-(w:ℝ)/p) =
      -(clipped p (p/L) (L^2) k w 0 x - n*((w:ℝ)/p)) by ring, abs_neg]
    exact h0

/-- The uniform transition kernel across a pair of consecutive base-`p` digits. -/
def ideal (p u v : ℕ) (c e : Fin 2) : ℝ :=
  ∑ b : Fin 2, ratio p (cutoff u c) b * ratio p (cutoff v b) e

lemma ideal_sum (p u v : ℕ) (c : Fin 2) : ∑ e : Fin 2, ideal p u v c e = 1 := by
  unfold ideal; rw [sum_comm]; simp only [←mul_sum,ratio_sum,mul_one]

lemma cutoff_le_of_lt {p u : ℕ} (hu : u < p) (c : Fin 2) : cutoff u c ≤ p := by
  unfold cutoff; omega

/-- Group of shifted ordinary counts with the two (ordinary, not modular) shift sums fixed. -/
def diagonalKernel (p D J k h : ℕ) (A B : Finset (ZMod p × ZMod p)) (u v : ℕ)
    (c e : Fin 2) : ℝ :=
  ∑ l ∈ shiftRange J k, ∑ m ∈ shiftRange J h,
    (Erdos66.Carry.kernel (p*p) (cell p D l m A) (cell p D (k-l) (h-m) B) (u+p*v) c e : ℝ)

/-- Underlying field target, before the two operand shifts and incoming carry. -/
def fieldDigit (p D k u : ℕ) (c : Fin 2) : ZMod p := (u:ZMod p)-(c:ℕ)-((k*D:ℕ):ZMod p)

/-- After conditioning on the shift sums, every root passes independent horizontal and vertical
    cutoff tests as the split shift indices vary. -/
theorem diagonalKernel_eq (p : ℕ) [NeZero p] (D J k h : ℕ) (A B : Finset (ZMod p × ZMod p))
    {u v : ℕ} (hu : u < p) (hv : v < p) (c e : Fin 2) :
    diagonalKernel p D J k h A B u v c e =
      ∑ b : Fin 2, ∑ z ∈ roots A B (fieldDigit p D k u c) (fieldDigit p D h v b),
        clipped p D J k (cutoff u c) b z.1 * clipped p D J h (cutoff v b) e z.2 := by
  let R b := roots A B (fieldDigit p D k u c) (fieldDigit p D h v b)
  calc _ = ∑ l ∈ shiftRange J k, ∑ m ∈ shiftRange J h, ∑ b : Fin 2, ∑ z ∈ R b,
              cut p D l (cutoff u c) b z.1 * cut p D m (cutoff v b) e z.2 := by
             refine sum_congr rfl fun l hl ↦ sum_congr rfl fun m hm ↦ ?_
             simpa only [Nat.add_sub_of_le (mem_shiftRange.mp hl).2.1,
               Nat.add_sub_of_le (mem_shiftRange.mp hm).2.1, fieldDigit,R] using
               kernel_cell_eq_sum_roots p D l (k-l) m (h-m) A B hu hv c e
       _ = ∑ l ∈ shiftRange J k, ∑ b : Fin 2, ∑ z ∈ R b,
              cut p D l (cutoff u c) b z.1 * clipped p D J h (cutoff v b) e z.2 := by
             apply sum_congr rfl; intro l _
             rw [sum_comm (t:=univ)]
             apply sum_congr rfl; intro b _
             rw [sum_comm (t:=R b)]; simp [clipped, mul_sum]
       _ = _ := by rw [sum_comm (t:=univ)]; apply sum_congr rfl; intro b _; rw [sum_comm (t:=R b)]; simp [clipped,sum_mul,R]

private lemma clipped_prod_close {p L w w' : ℕ} (hL : 0<L) (hp : 2*L^2 ≤ p) (hw : w ≤ p)
    (hw' : w' ≤ p) (x y : ZMod p) (k h : ℕ) (b e : Fin 2) :
    |clipped p (p/L) (L^2) k w b x * clipped p (p/L) (L^2) h w' e y -
      (((shiftRange (L^2) k).card:ℝ)*ratio p w b)*(((shiftRange (L^2) h).card:ℝ)*ratio p w' e)|
      ≤ 10*(L:ℝ)^3 := by
  let A := clipped p (p/L) (L^2) k w b x
  let B := clipped p (p/L) (L^2) h w' e y
  let M := ((shiftRange (L^2) k).card:ℝ)*ratio p w b
  let N := ((shiftRange (L^2) h).card:ℝ)*ratio p w' e
  change |A*B-M*N| ≤ _
  have hp' : p>0 := lt_of_lt_of_le (by positivity) hp
  have hm := ratio_mem hp' hw b
  have h1 : |A-M| ≤ 5*L := clipped_close hL hp hw x k b
  have h2 : |B-N| ≤ 5*L := clipped_close hL hp hw' y h e
  have h3 := clipped_mem p (p/L) (L^2) h w' e y
  have hB : |B| ≤ (L:ℝ)^2 := by rw [abs_of_nonneg h3.1]; exact h3.2.trans (by exact_mod_cast card_shiftRange_le ..)
  have hM : |M| ≤ (L:ℝ)^2 := by rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hm.1)]; exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hm.2).trans (by exact_mod_cast card_shiftRange_le ..)
  calc _ = |(A-M)*B+M*(B-N)| := by congr 1; ring
       _ ≤ |(A-M)*B|+|M*(B-N)| := abs_add_le ..
       _ = |A-M| * |B|+|M| * |B-N| := by rw [abs_mul,abs_mul]
       _ ≤ 5*L*((L:ℝ)^2)+(L:ℝ)^2*(5*L) := by gcongr
       _ = _ := by ring

/-- A fixed group of parabola index pairs, averaged over the splits of the two ordinary shift
sums. The estimate is absolute since even a very short diagonal is allowed. -/
theorem diagonalKernel_sum_close {p : ℕ} [NeZero p] {L : ℕ} (hL : 0<L) (hp : 2*L^2 ≤ p)
    {ι : Type*} (I : Finset ι) (A B : ι → Finset (ZMod p × ZMod p))
    {E : ℝ} (hbase : ∀ U V : ZMod p, |(∑ i ∈ I, ((roots (A i) (B i) U V).card:ℝ)) - I.card| ≤ E)
    (hcount : ∀ (i : ι), i∈I → ∀ U V : ZMod p, (roots (A i) (B i) U V).card ≤ 2)
    (k h : ℕ) {u v : ℕ} (hu : u<p) (hv : v<p) (c e : Fin 2) :
    |(∑ i ∈ I, diagonalKernel p (p/L) (L^2) k h (A i) (B i) u v c e) -
      (I.card:ℝ)*(shiftRange (L^2) k).card*(shiftRange (L^2) h).card*ideal p u v c e|
      ≤ 40*(L:ℝ)^3*I.card + 2*((shiftRange (L^2) k).card:ℝ)*(shiftRange (L^2) h).card*E := by
  let n : ℝ := (shiftRange (L^2) k).card
  let m : ℝ := (shiftRange (L^2) h).card
  let q b := ratio p (cutoff u c) b
  let r b := ratio p (cutoff v b) e
  let U := fieldDigit p (p/L) k u c
  let V b := fieldDigit p (p/L) h v b
  let R i b := roots (A i) (B i) U (V b)
  let G (b : Fin 2) (z : ZMod p × ZMod p) :=
    clipped p (p/L) (L^2) k (cutoff u c) b z.1 * clipped p (p/L) (L^2) h (cutoff v b) e z.2
  let M b := (n*q b)*(m*r b)
  have hterm (b : Fin 2) (z : ZMod p × ZMod p) : |G b z - M b| ≤ 10*(L:ℝ)^3 :=
    clipped_prod_close hL hp (cutoff_le_of_lt hu c) (cutoff_le_of_lt hv b) _ _ k h b e
  have heq : (∑ i ∈ I, diagonalKernel p (p/L) (L^2) k h (A i) (B i) u v c e) =
      ∑ b : Fin 2, ∑ i ∈ I, ∑ z ∈ R i b, G b z := by
    simp_rw [diagonalKernel_eq p _ _ _ _ _ _ hu hv c e]
    exact sum_comm
  have hM : (I.card:ℝ)*n*m*ideal p u v c e = ∑ b : Fin 2, (I.card:ℝ)*M b := by
    simp only [ideal,mul_sum]; apply sum_congr rfl; intro b _; dsimp [M,q,r]; ring
  have hmass (b : Fin 2) : |M b| ≤ n*m := by
    have hq := ratio_mem (NeZero.pos p) (cutoff_le_of_lt hu c) b
    have hr := ratio_mem (NeZero.pos p) (cutoff_le_of_lt hv b) e
    have hn : 0 ≤ n := Nat.cast_nonneg _
    have hm : 0 ≤ m := Nat.cast_nonneg _
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hn hq.1) (mul_nonneg hm hr.1))]
    exact mul_le_mul (mul_le_of_le_one_right hn hq.2) (mul_le_of_le_one_right hm hr.2) (mul_nonneg hm hr.1) hn
  have hper (b : Fin 2) : |(∑ i ∈ I, ∑ z ∈ R i b, G b z) - I.card*M b| ≤
      20*(L:ℝ)^3*I.card + n*m*E := by
    let tot : ℝ := ∑ i ∈ I, ((R i b).card:ℝ)
    have h1 : |(∑ i ∈ I, ∑ z ∈ R i b, G b z)-tot*M b| ≤ 20*(L:ℝ)^3*I.card := by
      have heq1 : (∑ i ∈ I, ∑ z ∈ R i b, G b z)-tot*M b =
          ∑ i ∈ I, ∑ z ∈ R i b, (G b z - M b) := by simp [tot,sum_sub_distrib,sum_mul]
      rw [heq1]
      calc _ ≤ ∑ i ∈ I, |∑ z ∈ R i b, (G b z - M b)| := abs_sum_le_sum_abs ..
           _ ≤ ∑ i ∈ I, ∑ z ∈ R i b, |G b z - M b| := by
             apply sum_le_sum; intro i _; exact abs_sum_le_sum_abs ..
           _ ≤ ∑ i ∈ I, ∑ _z ∈ R i b, 10*(L:ℝ)^3 := by
             gcongr with i _ z _; exact hterm b z
           _ ≤ ∑ _i ∈ I, (2:ℝ)*(10*(L:ℝ)^3) := by
             apply sum_le_sum; intro i hi
             simp only [sum_const,nsmul_eq_mul]
             exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount i hi U (V b)) (by positivity)
           _ = _ := by simp; ring
    have h2 : |tot*M b - I.card*M b| ≤ n*m*E := by
      rw [←sub_mul,abs_mul,mul_comm]
      exact mul_le_mul (hmass b) (hbase U (V b)) (abs_nonneg _) (by positivity)
    exact (abs_sub_le _ (tot*M b) _).trans (add_le_add h1 h2)
  rw [heq, show (I.card:ℝ)*(shiftRange (L^2) k).card*(shiftRange (L^2) h).card*ideal p u v c e = _ from hM, ←sum_sub_distrib]
  calc _ ≤ ∑ b : Fin 2, |(∑ i ∈ I, ∑ z ∈ R i b, G b z) - I.card*M b| := abs_sum_le_sum_abs ..
       _ ≤ ∑ _b : Fin 2, (20*(L:ℝ)^3*I.card+n*m*E) := sum_le_sum fun b _ ↦ hper b
       _ = _ := by simp [n,m]; ring

end
end Erdos66.ShiftSmooth
