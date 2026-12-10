import Submission.D713BookClean

/-! Integral weighted wedge count. The weight `3k-i` is the tangent to
`2k √(k/i)` at `i=k`. Using integral weights also charges one unit for a
mismatched wedge when collecting the reciprocal-codegree budget. Indeed,
`4k³ - d(3k-d)² = (4k-d)(k-d)²`, strictly positive for `d ≤ 2k`, `d ≠ k`. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

open SimpleGraph Finset
open scoped Classical
namespace D713.BookBounds

def load (k i : ℕ) := 3*k-i

private theorem cubic {k d : ℕ} (hk : 0 < k) (hd : d ≤ 2*k) :
    d * load k d ^ 2 ≤ 4*k^3 ∧ (d * load k d ^ 2 = 4*k^3 → d = k) := by
  have hsub : d ≤ 3*k := by omega
  have hp : 0 < 4*(k : ℤ) - d := by omega
  have h0 := mul_nonneg hp.le (sq_nonneg ((k : ℤ)-d))
  constructor
  · unfold load; zify [hsub]; nlinarith only [h0]
  · intro h; by_contra he
    have hpos := mul_pos hp (sq_pos_of_ne_zero (show (k : ℤ)-d ≠ 0 by omega))
    unfold load at h; zify [hsub] at h; nlinarith only [hpos,h]

private theorem atoms {k d i j : ℕ} (hk : 0 < k) (hp : 0 < d) (hdi : d ≤ i) (hdj : d ≤ j)
    (hi : i ≤ 2*k) (hj : j ≤ 2*k) :
    d*(load k i * load k j) ≤ 4*k^3 ∧
      (d*(load k i * load k j) = 4*k^3 → d = k ∧ i = d ∧ j = d) := by
  have li : load k i ≤ load k d := by unfold load; omega
  have lj : load k j ≤ load k d := by unfold load; omega
  have pi : 0 < load k i := by unfold load; omega
  have pd : 0 < load k d := by omega
  have h₁ := Nat.mul_le_mul li lj
  have hc := cubic hk (hdi.trans hi)
  rw [sq] at hc
  have h₂ := Nat.mul_le_mul_left d h₁
  refine ⟨h₂.trans hc.1, fun he ↦ ⟨hc.2 (by omega), ?_, ?_⟩⟩
  · by_contra! hn
    have hl : load k i < load k d := by unfold load; omega
    have := Nat.mul_lt_mul_of_pos_left ((Nat.mul_le_mul_left _ lj).trans_lt (Nat.mul_lt_mul_of_pos_right hl pd)) hp
    omega
  · by_contra! hn
    have hl : load k j < load k d := by unfold load; omega
    have := Nat.mul_lt_mul_of_pos_left ((Nat.mul_lt_mul_of_pos_left hl pi).trans_le (Nat.mul_le_mul_right _ li)) hp
    omega

variable {V : Type*} [Fintype V]
noncomputable def weight (G : SimpleGraph V) (k M : ℕ) (v x : V) := load k (label G M v x).card
noncomputable def mass (G : SimpleGraph V) (k M : ℕ) (v : V) := ∑ x ∈ nbr G v, weight G k M v x

def Agree (G : SimpleGraph V) (k M : ℕ) (v x y : V) : Prop :=
  (label G M v x).card = k ∧ label G M v x = label G M v y

noncomputable def misses (G : SimpleGraph V) (k M : ℕ) (v x : V) : Finset V :=
  (nbr G v).filter fun y ↦ ¬ Agree G k M v x y
noncomputable def errors (G : SimpleGraph V) (k M : ℕ) (v : V) := ∑ x ∈ nbr G v, (misses G k M v x).card

def errCoeff (k t M : ℕ) := (1 + 2*(t-1)*(M+1)) * (2*k*(3*k)^2 + 1)

variable {G : SimpleGraph V} {k M : ℕ}
local notation "t" => (2*k-1)

theorem mass_lower (hk : 0 < k) (hM : 2*t+2 ≤ M) (hf : (bookCount k).Free G) (hc : CleanAt G M) :
    4*k*G.edgeFinset.card ≤ ∑ v, mass G k M v := by
  have he (v x) (h : G.Adj v x) : 4*k ≤ weight G k M v x + weight G k M x v := by
    have := label_budget hM hf hc h; unfold weight load; omega
  have h := sum_le_sum (s := univ) fun v _ ↦ sum_le_sum (s := nbr G v) fun x hx ↦ he v x (mem_nbr.mp hx)
  simp only [sum_const, smul_eq_mul, sum_add_distrib, ← sum_mul, nbr_handshake] at h
  rw [nbr_swap G (fun x v ↦ weight G k M v x)] at h
  unfold mass; nlinarith only [h]

/-- Strengthened second moment: ordered wedges whose incident labels do not
agree on a `k`-set are paid for in the very same bound. -/
theorem moment (hk : 0 < k) (hM : 2*t+2 ≤ M) (hf : (bookCount k).Free G) (hc : CleanAt G M) :
    2*k * ∑ v, mass G k M v ^ 2 + ∑ v, errors G k M v ≤
    (Fintype.card V)^2 * (8*k^4) + 2*G.edgeFinset.card * errCoeff k t M := by
  classical
  let W := weight G k M
  let E (v x y : V) := if Agree G k M v x y then 0 else 1
  let H v x y := 2*k*(W v x * W v y) + E v x y
  let F v x y := if v ∈ cn G x y ∧ y ∉ bad G M v x then H v x y else 0
  let B := 2*k*(3*k)^2+1
  have hbudget (x y v) : (cn G x y).card * F v x y ≤ 8*k^4 := by
    dsimp [F]; split_ifs with h
    · let d := (cn G x y).card
      let i := (label G M v x).card
      let j := (label G M v y).card
      have hx := (mem_cn.mp h.1).1.symm
      have hy := (mem_cn.mp h.1).2.symm
      obtain ⟨si,sj⟩ := cn_sub_labels hx hy h.2
      have di : d ≤ i := card_le_card si
      have dj : d ≤ j := card_le_card sj
      have hi : i ≤ 2*k := by have := label_budget hM hf hc hx; dsimp [i]; omega
      have hj : j ≤ 2*k := by have := label_budget hM hf hc hy; dsimp [j]; omega
      have ha := atoms hk (show 0 < d from card_pos.mpr ⟨v,h.1⟩) di dj hi hj
      have eqv (he : d*(load k i * load k j) = 4*k^3) : Agree G k M v x y := by
        obtain ⟨dk,id',jd⟩ := ha.2 he
        exact ⟨id'.trans dk, (eq_of_subset_of_card_le si id'.le).symm.trans (eq_of_subset_of_card_le sj jd.le)⟩
      change d * (2*k*(load k i * load k j) + E v x y) ≤ _
      by_cases ag : Agree G k M v x y
      · simp only [E, if_pos ag, Nat.add_zero]
        nlinarith only [Nat.mul_le_mul_left (2*k) ha.1]
      · simp only [E, if_neg ag]
        have hlt : d*(load k i * load k j)+1 ≤ 4*k^3 := lt_of_le_of_ne ha.1 (fun he ↦ ag (eqv he))
        nlinarith only [Nat.mul_le_mul_left (2*k) hlt, di.trans hi]
    · simp
  have hpair (x y) : ∑ v, F v x y ≤ 8*k^4 := by
    have restrict : ∑ v, F v x y = ∑ v ∈ cn G x y, F v x y := by
      symm; apply sum_subset (subset_univ _); intro v _ hv; simp only [F,hv,false_and,if_false]
    rw [restrict]
    by_cases he : (cn G x y).Nonempty
    · apply Nat.le_of_mul_le_mul_left _ (card_pos.mpr he)
      rw [mul_sum]; simpa using sum_le_sum (s := cn G x y) fun v _ ↦ hbudget x y v
    · simp [not_nonempty_iff_eq_empty.mp he]
  have per (v x y : V) (hx : x ∈ nbr G v) (hy : y ∈ nbr G v) :
      H v x y ≤ F v x y + (if y ∈ bad G M v x then B else 0) := by
    have hv : v ∈ cn G x y := mem_cn.mpr ⟨(mem_nbr.mp hx).symm,(mem_nbr.mp hy).symm⟩
    by_cases hb : y ∈ bad G M v x
    · simp only [F,hb,not_true_eq_false,and_false,if_false,if_true,zero_add]
      have h (z) : W v z ≤ 3*k := Nat.sub_le ..
      have h₁ := Nat.mul_le_mul_left (2*k) (Nat.mul_le_mul (h x) (h y))
      dsimp [H,B,E]; split_ifs <;> rw [sq] <;> omega
    · simp only [F,hv,hb,not_false_eq_true,and_self,if_true,if_false,add_zero,le_refl]
  have sumH (v) : ∑ x ∈ nbr G v, ∑ y ∈ nbr G v, H v x y = 2*k*mass G k M v^2 + errors G k M v := by
    simp only [H,sum_add_distrib,← mul_sum, ← sum_mul, card_filter, ite_not, E, errors, misses, mass, W, sq]
  have sumB (v x) (hx : x ∈ nbr G v) :
      ∑ y ∈ nbr G v, (if y ∈ bad G M v x then B else 0) ≤ errCoeff k t M := by
    rw [← sum_filter]
    have eq : (nbr G v).filter (· ∈ bad G M v x) = bad G M v x :=
      filter_mem_eq_inter .. |>.trans (inter_eq_right.mpr (filter_subset ..))
    rw [eq,sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (bad_bound hf (mem_nbr.mp hx))
  have sumF : (∑ v, ∑ x ∈ nbr G v, ∑ y ∈ nbr G v, F v x y) ≤ (Fintype.card V)^2 * (8*k^4) := calc
    _ ≤ ∑ v : V, ∑ x : V, ∑ y : V, F v x y := by
      apply sum_le_sum; intro v _
      exact (sum_le_sum fun x _ ↦ (sum_le_univ_sum_of_nonneg fun y ↦ Nat.zero_le (F v x y))).trans (sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _)
    _ = ∑ x : V, ∑ y : V, ∑ v : V, F v x y := by rw [sum_comm]; congr! 1 with x; rw [sum_comm]
    _ ≤ ∑ _x : V, ∑ _y : V, 8*k^4 := by gcongr with x _ y; exact hpair x y
    _ = _ := by simp; ring
  calc
    _ = ∑ v : V, ∑ x ∈ nbr G v, ∑ y ∈ nbr G v, H v x y := by simp only [sumH,sum_add_distrib,mul_sum]
    _ ≤ ∑ v, ∑ x ∈ nbr G v, ∑ y ∈ nbr G v, (F v x y + (if y ∈ bad G M v x then B else 0)) :=
      sum_le_sum fun v _ ↦ sum_le_sum fun x hx ↦ sum_le_sum fun y hy ↦ per v x y hx hy
    _ ≤ _ := by
      simp only [sum_add_distrib]
      apply Nat.add_le_add sumF
      calc _ ≤ ∑ v, ∑ _x ∈ nbr G v, errCoeff k t M := sum_le_sum fun v _ ↦ sum_le_sum fun x hx ↦ sumB v x hx
           _ = _ := by simp [← sum_mul, nbr_handshake]

end D713.BookBounds
