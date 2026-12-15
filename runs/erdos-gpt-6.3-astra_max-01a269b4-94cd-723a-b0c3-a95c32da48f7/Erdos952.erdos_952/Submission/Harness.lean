import Submission.Transport
import Submission.Greedy
import Submission.Compare

/-! Consequences of the prefix estimates and basic operations on tests. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {K j h b l r m u : ℕ} {I : Finset SP} {M : Mask} {g : Pred} {z : Path}

theorem card_nonempty {α : Type*} {A : Finset α} {a : ℤ} (ha : E a ≤ (A.card:ℝ)) : A.Nonempty :=
  card_pos.mp (Nat.cast_pos.mp ((E_pos _).trans_le ha))

theorem nat_E {x n : ℕ} (h : x ≤ 2^n) : (x:ℝ) ≤ E n := by
  rw [← E_natCast]; exact_mod_cast h

theorem order_E {a b : ℤ} (h : a ≤ b) : E a ≤ E b := E_le.mpr h

theorem cost_bound (sc : Scale K j h) (hI : Band j I) (w : Walk K (2^l) z)
    {D : Pref} (gr : Groups I (2^m) D) (hmi : 2^m ≤ I.card)
    (hM : regular I l M (2^m)) (hu : u ≤ l) (hur : u ≤ 2^r) :
    (𝔼 i ∈ I, cost l u (predict l z M D) i) ≤ E (6*(h:ℤ) + r - m) := by
  have bnd := groups_cost sc hI gr (show 1 ≤ 2^m from Nat.one_le_two_pow) hmi hM hu
    (fun J hJ hc ↦ chain_transport w sc.hK hu M hc (hI.sub hJ).card)
  have hh := sc.hbig
  refine bnd.trans ?_
  rw [E_natCast]
  have huu := E_sum_le (nat_E hur) (one_le_E (Int.natCast_nonneg r))
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left huu (E_nonneg _)) (E_nonneg _)).trans ?_
  rw [E_mul, E_div, E_le]; omega

theorem clear_regular (I : Finset SP) (l m : ℕ) : regular I l clear m := by
  intro u _ t _ s _; simp [changes, clear]; positivity

theorem clear_sparse (I : Finset SP) (l : ℕ) {d : ℝ} (hd : 0 ≤ d) : sparse I l clear d := by
  intro t _; simp [clear]; positivity

variable {i : SP}

theorem Test.mean_lo (f : Test i b) : 0 ≤ f.mean :=
  div_nonneg (sum_nonneg (fun a _ ↦ f.lo a)) (Nat.cast_nonneg _)

theorem Test.mean_hi (f : Test i b) : f.mean ≤ 1 := div_le_one_of_le₀ f.mass (Nat.cast_nonneg _)

theorem shift_sum (a : F i) (v : F i → ℝ) : (∑ x, v (x+a)) = ∑ x, v x :=
  Equiv.sum_comp (Equiv.addRight a) v

theorem shift_sum' (a : F i) (v : F i → ℝ) : (∑ x, v (a+x)) = ∑ x, v x :=
  Equiv.sum_comp (Equiv.addLeft a) v

def Test.shift (f : Test i b) (a : F i) : Test i b where
  val x := f (a+x)
  lo _ := f.lo _
  hi _ := f.hi _
  mass := (shift_sum' a f).le.trans f.mass

theorem peak_ge (u : ℕ) (z : Path) (f : Tests b) (i : SP) (t : ℕ) (a : F i) :
    (𝔼 s ∈ blk u t, f i (a + pos z i s)) ≤ peak u z f i t :=
  le_sup' (fun x ↦ 𝔼 s ∈ blk u t, f i (x + pos z i s)) (mem_univ a)

theorem peak_nn (u : ℕ) (z : Path) (f : Tests b) (i : SP) (t : ℕ) : 0 ≤ peak u z f i t :=
  (expect_nonneg (fun _ _ ↦ (f i).lo _)).trans (peak_ge u z f i t 0)

theorem peak_le (u : ℕ) (z : Path) (f : Tests b) (i : SP) (t : ℕ) : peak u z f i t ≤ E b :=
  sup'_le _ _ (fun _ _ ↦ expect_le (blk_ne ..) (fun _ _ ↦ (f i).hi _))

theorem peak_choice (u : ℕ) (z : Path) (f : Tests b) (i : SP) (t : ℕ) :
    ∃ a : F i, (𝔼 s ∈ blk u t, f i (a + pos z i s)) = peak u z f i t := by
  obtain ⟨a, _, he⟩ := exists_mem_eq_sup' univ_nonempty
    (fun x ↦ 𝔼 s ∈ blk u t, f i (x + pos z i s))
  exact ⟨a,he.symm⟩

theorem mix_nn {v : F i → ℝ} (hv : ∀ a, 0 ≤ v a) (f : Test i b) (a : F i) :
    0 ≤ mix v f a := sum_nonneg fun _ _ ↦ mul_nonneg (hv _) (f.lo _)

theorem mix_hi {v : F i → ℝ} (hv : ∀ a, 0 ≤ v a) (hv' : ∑ a, v a ≤ 1) (f : Test i b) (a : F i) :
    mix v f a ≤ E b := by
  refine (sum_le_sum (g:=fun x ↦ v x * E b) fun _ _ ↦ mul_le_mul_of_nonneg_left (f.hi _) (hv _)).trans ?_
  rw [← sum_mul]; exact mul_le_of_le_one_left (E_nonneg _) hv'

theorem mix_sum (v : F i → ℝ) (f : F i → ℝ) :
    ∑ x, mix v f x = (∑ a, v a) * ∑ y, f y := by
  unfold mix; rw [sum_comm]; simp_rw [← mul_sum, shift_sum', sum_mul]

theorem mix_mass {v : F i → ℝ} (_hv : ∀ a, 0 ≤ v a) (hv' : ∑ a, v a ≤ 1) (f : Test i b) :
    ∑ x, mix v f x ≤ i.p := by
  rw [mix_sum]
  exact (mul_le_of_le_one_left (sum_nonneg (fun a _ ↦ f.lo a)) hv').trans f.mass

/-- Cap the output of a translation average. -/
def crop (c : ℕ) (f : Test i b) (v : F i → ℝ) (hv : ∀ a, 0 ≤ v a) (hv' : ∑ a, v a ≤ 1) : Test i c where
  val a := min (mix v f a) (E c)
  lo a := le_min (mix_nn hv f a) (E_nonneg _)
  hi _ := min_le_right ..
  mass := (sum_le_sum (fun _ _ ↦ min_le_left _ _)).trans (mix_mass hv hv' f)

/-- Amount of mass of a measure on F at atoms above a threshold. -/
def heavy (c : ℕ) {i : SP} (v : F i → ℝ) : ℝ :=
  ∑ a, if E c < (i.p:ℝ) * v a then v a else 0

/-- Keep only the complementary atoms. -/
def trim (c : ℕ) {i : SP} (v : F i → ℝ) (a : F i) : ℝ :=
  if E c < (i.p:ℝ) * v a then 0 else v a

theorem trim_nn (c : ℕ) {v : F i → ℝ} (hv : ∀ a, 0 ≤ v a) (a : F i) : 0 ≤ trim c v a := by
  unfold trim; split <;> simp [hv]

theorem trim_le (c : ℕ) {v : F i → ℝ} (hv : ∀ a, 0 ≤ v a) (a : F i) : trim c v a ≤ v a := by
  unfold trim; split <;> simp [hv]

theorem trim_sum (c : ℕ) (v : F i → ℝ) : ∑ a, trim c v a + heavy c v = ∑ a, v a := by
  simp only [heavy, trim, ← sum_add_distrib]; exact sum_congr rfl fun _ _ ↦ by split <;> simp

theorem heavy_nn (c : ℕ) {v : F i → ℝ} (hv : ∀ a, 0 ≤ v a) : 0 ≤ heavy c v :=
  sum_nonneg fun _ _ ↦ by split <;> simp [hv]

theorem heavy_le (c : ℕ) {v : F i → ℝ} (hv : ∀ a, 0 ≤ v a) : heavy c v ≤ ∑ a, v a :=
  sum_le_sum fun _ _ ↦ by split <;> simp [hv]

theorem heavy_sq (c : ℕ) {v : F i → ℝ} (hv : ∀ a, 0 ≤ v a) :
    heavy c v ≤ (i.p:ℝ) * (∑ a, v a ^ 2) / E c := by
  rw [le_div_iff₀ (E_pos _), heavy, sum_mul, mul_sum]
  apply sum_le_sum; intro a _; split
  · rename_i h; rw [sq, ← mul_assoc, mul_comm (v a)]; exact mul_le_mul_of_nonneg_right h.le (hv a)
  · simp; positivity

end Moat
