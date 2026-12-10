import Submission.Construction.PBase
import Submission.Algebraic.BCQuotas

/-! Euclidean arm word. The hub count is `h=n+1`, the link count is `h+d`.
Thus the floor increments for `d` are the floor increments for `p=h+d`
minus one; the first hub has one extra arm, including for a reciprocal. -/
namespace PP.PB
open Finset BC.Quota

def arms (n d i : ℕ) := q n d (i+1) - q n d i + (if i=0 then 1 else 0)

def schedule (k n d : ℕ) : Page := ⟨k,0,n+1,arms n d⟩

theorem arms_eq (n d : ℕ) (i : Fin (n+1)) : arms n d i=leaves n d i := by
  simp only [arms,leaves,Fin.val_eq_zero_iff]

theorem arms_prefix (n d u : ℕ) : ∑ i∈range u, arms n d i=q n d u + (if u=0 then 0 else 1) := by
  rw [show (∑ i∈range u, arms n d i) = _ from sum_add_distrib, sum_range_tsub (q_mono n d)]
  simp [q]; split_ifs <;> omega

@[simp] theorem schedule_p (k n d : ℕ) : (schedule k n d).p=n+1+d := by
  change n+1-0-1 + ∑ i∈Ico 0 (n+1), arms n d i = _
  rw [Nat.Ico_zero_eq_range,arms_prefix]; simp [q]; omega

@[simp] theorem schedule_e (k n d : ℕ) : (schedule k n d).e=n+1+k*(n+1+d) := by
  simp [Page.e,schedule_p]; rfl

@[simp] theorem schedule_a (k n d : ℕ) : (schedule k n d).a=n+1+(k-1)*(n+1+d) := by
  simp [Page.a,schedule_p]; rfl

/-- Internal links of any nonempty hub interval fit in its prorated quota.
The lost inter-hub link pays for the possible carry off the first interval. -/
theorem quota_interval (k n d i j : ℕ) (hij : i<j) :
    (n+1)*((schedule k n d).sub i j).p ≤ (j-i)*(n+1+d) := by
  let L := ∑ z∈Ico i j, arms n d z
  change (n+1)*(j-i-1+L) ≤ (j-i)*(n+1+d)
  have tel := sum_range_add_sum_Ico (arms n d) hij.le
  rw [arms_prefix,arms_prefix] at tel
  change (q n d i + (if i=0 then 0 else 1)) + L = _ at tel
  rw [if_neg (show j≠0 by omega)] at tel
  have top : (n+1)*q n d j ≤ j*d := Nat.mul_div_le ..
  have bot : i*d < (n+1)*(q n d i+1) := Nat.lt_mul_div_succ _ (Nat.succ_pos _)
  have len : j-i-1+1=j-i := by omega
  have ha := congrArg (fun z => z*(n+1)) len
  have hb := congrArg (fun z => z*d) (Nat.sub_add_cancel hij.le)
  by_cases zero : i=0
  · subst i; simp [q] at tel
    change L=q n d j+1 at tel
    simp only [Nat.sub_zero] at ha ⊢
    rw [tel]; linarith only [top,ha]
  · rw [if_neg zero] at tel
    nlinarith only [top,bot,congrArg (fun z => (n+1)*z) tel,ha,hb]

theorem schedule_budget (k n d : ℕ) : (schedule k n d).Budget ((n+1+d : ℕ)/(↑(schedule k n d).e : ℝ)) := by
  intro i j _ hij _
  let L := ((schedule k n d).sub i j).p
  have bound : (n+1)*L ≤ (j-i)*(n+1+d) := quota_interval k n d i j hij
  have realBound : (↑(n+1 : ℕ):ℝ)*L ≤ (↑(j-i):ℝ)*(↑(n+1+d : ℕ):ℝ) := by exact_mod_cast bound
  change (L:ℝ) ≤ _ * (↑(j-i+k*L) : ℝ)
  rw [schedule_e,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  push_cast only [Nat.cast_add,Nat.cast_mul] at realBound ⊢; linarith only [realBound]

/-- Parameters for every positive fraction strictly below one half. No
reduction/coprimality precondition is needed. -/
theorem params_spec {p q : ℕ} (hp : 0<p) (hlt : 2*p<q) :
    let k := (q-1)/p
    let n := (q-1)%p
    2≤k ∧ p=n+1+(p-(n+1)) ∧ q=n+1+k*p := by
  dsimp only
  have hn := Nat.mod_lt (q-1) hp
  have decomp := Nat.mod_add_div (q-1) p
  rw [Nat.mul_comm] at decomp
  exact ⟨(Nat.le_div_iff_mul_le hp).mpr (by omega),by omega,by omega⟩

def canonical (p q : ℕ) : Page :=
  let n := (q-1)%p
  schedule ((q-1)/p) n (p-(n+1))

end PP.PB
