import FormalConjecturesUtil

/-! # A threshold for a dense family of intervals and a rich-place energy estimate

If the two ends of a family of intervals are drawn from lists of labels with bounded
pair multiplicities, one threshold hits a quadratic fraction of the intervals.  This
allows a *global* cutoff on the weights of the lines before using a rich-point estimate.
-/

namespace Erdos104.OrchardLock
open Finset

variable {I J E P F : Type*}

/-- Each column with total weight `m` contributes at least `m²/(2d)` to the
sum of the numbers of intervals containing the thresholds `f i₀`. -/
private lemma column_lock [LinearOrder F] (S : Finset I) (f : I → F) (g : F)
    (w : I → ℕ) (d : ℕ) (h : ∀ i ∈ S, w i ≠ 0 → f i ≤ g) (hcap : ∀ i ∈ S, w i ≤ d) :
    (∑ i ∈ S, w i)^2 ≤ 2*d*∑ i₀ ∈ S, ∑ i ∈ S,
      if f i ≤ f i₀ ∧ f i₀ ≤ g then w i else 0 := by
  classical
  let V (i k : I) : ℕ := if f i ≤ f k ∧ f k ≤ g then w i else 0
  change _ ≤ 2*d*∑ k ∈ S, ∑ i ∈ S, V i k
  calc
    _ = ∑ i ∈ S, ∑ k ∈ S, w i * w k := by rw [sq, sum_mul]; simp only [mul_sum]
    _ ≤ ∑ i ∈ S, ∑ k ∈ S, (d * V i k + d * V k i) := by
      refine sum_le_sum (fun i hi ↦ sum_le_sum (fun k hk ↦ ?_))
      by_cases hwi : w i = 0
      · simp [hwi]
      by_cases hwk : w k = 0
      · simp [hwk]
      rcases le_total (f i) (f k) with hik|hki
      · have hh : V i k = w i := if_pos ⟨hik, h k hk hwk⟩
        rw [hh, Nat.mul_comm (w i)]
        exact (Nat.mul_le_mul_right _ (hcap k hk)).trans (Nat.le_add_right ..)
      · have hh : V k i = w k := if_pos ⟨hki, h i hi hwi⟩
        rw [hh]
        exact (Nat.mul_le_mul_right _ (hcap i hi)).trans (Nat.le_add_left ..)
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum]
      rw [sum_comm (f := fun i k ↦ V i k)]
      ring

/-- A common threshold for bounded-weight ordered pairs, with no assumption on the
relative frequencies or magnitudes of the endpoint values. -/
theorem threshold [LinearOrder F] (S : Finset I) (T : Finset J) (hS : S.Nonempty)
    (f : I → F) (g : J → F) (w : I → J → ℕ) (d : ℕ)
    (ho : ∀ i ∈ S, ∀ j ∈ T, w i j ≠ 0 → f i ≤ g j)
    (hc : ∀ i ∈ S, ∀ j ∈ T, w i j ≤ d) :
    ∃ i₀ ∈ S, (∑ j ∈ T, ∑ i ∈ S, w i j)^2 ≤
      2*d*S.card*T.card * ∑ j ∈ T, ∑ i ∈ S, if f i ≤ f i₀ ∧ f i₀ ≤ g j then w i j else 0 := by
  classical
  let B (x : I) (j : J) := ∑ i ∈ S, if f i ≤ f x ∧ f x ≤ g j then w i j else 0
  obtain ⟨x,hx,hm⟩ := exists_max_image S (fun x ↦ ∑ j ∈ T, B x j) hS
  refine ⟨x,hx,?_⟩
  change _ ≤ 2*d*S.card*T.card * ∑ j ∈ T, B x j
  have hsum := sum_le_sum (s := T) fun j hj ↦ column_lock S f (g j) (fun i ↦ w i j) d
    (fun i hi ↦ ho i hi j hj) (fun i hi ↦ hc i hi j hj)
  change _ ≤ ∑ j ∈ T, (2*d * ∑ x ∈ S, B x j) at hsum
  rw [← mul_sum, sum_comm (s := T) (t := S)] at hsum
  have hmax : ∑ x ∈ S, ∑ j ∈ T, B x j ≤ S.card * ∑ j ∈ T, B x j :=
    (sum_le_sum hm).trans_eq (by simp)
  calc
    _ ≤ T.card * ∑ j ∈ T, (∑ i ∈ S, w i j)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ T.card * (2*d*(S.card*∑ j ∈ T, B x j)) :=
      Nat.mul_le_mul_left _ (hsum.trans (Nat.mul_le_mul_left _ hmax))
    _ = _ := by ring

private lemma fiber2 [DecidableEq I] [DecidableEq J] (edges : Finset E) (S : Finset I) (T : Finset J)
    (a : E → I) (b : E → J) (ha : ∀ e ∈ edges, a e ∈ S) (hb : ∀ e ∈ edges, b e ∈ T) :
    edges.card = ∑ j ∈ T, ∑ i ∈ S, (edges.filter (fun e ↦ a e = i ∧ b e = j)).card := by
  rw [card_eq_sum_card_fiberwise (f := b) hb]
  refine sum_congr rfl (fun j _ ↦ ?_)
  rw [card_eq_sum_card_fiberwise (f := a) (t := S) (fun e he ↦ ha e (mem_filter.mp he).1)]
  simp only [filter_filter, and_comm]

/-- A single threshold stabbing intervals `[f (a e),g (b e)]` from a finite family of
marks. The only multiplicity hypothesis is the bound on a pair of *labels*. -/
theorem interval_marks [LinearOrder F] [DecidableEq I] [DecidableEq J]
    (edges : Finset E) (S : Finset I) (T : Finset J) (hS : S.Nonempty)
    (a : E → I) (b : E → J) (f : I → F) (g : J → F)
    (ha : ∀ e ∈ edges, a e ∈ S) (hb : ∀ e ∈ edges, b e ∈ T)
    (ho : ∀ e ∈ edges, f (a e) ≤ g (b e)) (d : ℕ)
    (hcap : ∀ i ∈ S, ∀ j ∈ T, (edges.filter (fun e ↦ a e = i ∧ b e = j)).card ≤ d) :
    ∃ x ∈ S, edges.card^2 ≤ 2*d*S.card*T.card *
      (edges.filter (fun e ↦ f (a e) ≤ f x ∧ f x ≤ g (b e))).card := by
  classical
  let w i j := (edges.filter (fun e ↦ a e = i ∧ b e = j)).card
  have hf (i : I) (_ : i ∈ S) (j : J) (_ : j ∈ T) (hw : w i j ≠ 0) : f i ≤ g j := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hw)
    obtain ⟨hem,rfl,rfl⟩ := mem_filter.mp he
    exact ho e hem
  obtain ⟨x,hx,H⟩ := threshold S T hS f g w d hf hcap
  refine ⟨x,hx,?_⟩
  let E' := edges.filter (fun e ↦ f (a e) ≤ f x ∧ f x ≤ g (b e))
  change _ ≤ _ * E'.card
  rw [fiber2 edges S T a b ha hb, fiber2 E' S T a b (fun e he ↦ ha e (mem_filter.mp he).1)
    (fun e he ↦ hb e (mem_filter.mp he).1)]
  refine H.trans (Nat.mul_le_mul_left _ (sum_le_sum fun j _ ↦ sum_le_sum fun i _ ↦ ?_))
  split_ifs with h
  · apply card_le_card
    intro e he
    obtain ⟨hem,hai,hbj⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hem, hai ▸ hbj ▸ h⟩,hai,hbj⟩
  · exact Nat.zero_le _

/-- Summing a rich-place bound on a truncated range incurs no logarithmic loss.
In the application `A` is a constant times (line weight cap) times (total weight)²,
and `B` a constant times the total weight. -/
theorem truncated_energy (S : Finset P) (w : P → ℝ) {L U A B : ℝ}
    (hL : 0 < L) (hLU : L ≤ U) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ht : ∀ h : ℝ, L ≤ h → ((S.filter (fun p ↦ h ≤ w p)).card : ℝ) ≤ A/h^3 + B/h) :
    ∑ p ∈ S with L ≤ w p ∧ w p ≤ U, w p^2 ≤ 8*A/L + 8*B*U := by
  classical
  have h2 : (1:ℝ) < 2 := by norm_num
  obtain ⟨N,hN,hN'⟩ := exists_nat_pow_near ((one_le_div₀ hL).mpr hLU) h2
  let r (j : ℕ) := (2:ℝ)^j * L
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  have hm (j : ℕ) : L ≤ r j := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (one_le_pow₀ h2.le (n := j)) hL.le
  let Q := S.filter (fun p ↦ L ≤ w p ∧ w p ≤ U)
  let hit (p : P) (j : ℕ) : Prop := r j ≤ w p ∧ w p < 2*r j
  have hcover (p : P) (hp : p ∈ Q) : ∃ j ∈ range (N+1), hit p j := by
    obtain ⟨_,hpL,hpU⟩ := mem_filter.mp hp
    obtain ⟨j,hj,hj'⟩ := exists_nat_pow_near ((one_le_div₀ hL).mpr hpL) h2
    have hjN : j < N+1 := (pow_right_strictMono₀ h2).lt_iff_lt.mp
      ((hj.trans (div_le_div_of_nonneg_right hpU hL.le)).trans_lt hN')
    refine ⟨j,mem_range.mpr hjN, (le_div_iff₀ hL).mp hj, ?_⟩
    simpa only [r,pow_succ,mul_assoc,mul_left_comm,mul_comm] using (div_lt_iff₀ hL).mp hj'
  have hband (j : ℕ) : (∑ p ∈ Q, if hit p j then w p^2 else 0) ≤
      4*A/L*(1/2)^j + 4*B*L*2^j := by
    rw [← sum_filter]
    let Z := Q.filter (fun p ↦ hit p j)
    have hZ : Z ⊆ S.filter (fun p ↦ r j ≤ w p) := by
      intro p hp
      obtain ⟨hpQ,hpj⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨(mem_filter.mp hpQ).1,hpj.1⟩
    have hcard : (Z.card:ℝ) ≤ A/(r j)^3+B/r j :=
      (Nat.cast_le.mpr (card_le_card hZ)).trans (ht (r j) (hm j))
    calc
      _ ≤ ∑ _p ∈ Z, (2*r j)^2 := by
        refine sum_le_sum (fun p hp ↦ ?_)
        have hpj : hit p j := (mem_filter.mp hp).2
        exact pow_le_pow_left₀ ((hr j).le.trans hpj.1) hpj.2.le _
      _ = (Z.card:ℝ)*(2*r j)^2 := by simp
      _ ≤ (A/(r j)^3+B/r j)*(2*r j)^2 := mul_le_mul_of_nonneg_right hcard (sq_nonneg _)
      _ = _ := by
        dsimp [r]
        rw [div_pow,one_pow]
        field_simp
        ring
  have hc : (∑ p ∈ Q, w p^2) ≤ ∑ j ∈ range (N+1), ∑ p ∈ Q,
      if hit p j then w p^2 else 0 := by
    rw [sum_comm]
    refine sum_le_sum (fun p hp ↦ ?_)
    obtain ⟨j,hj,hpj⟩ := hcover p hp
    calc
      _ = (if hit p j then w p ^ 2 else 0) := by rw [if_pos hpj]
      _ ≤ _ := single_le_sum (f := fun k ↦ if hit p k then w p ^ 2 else 0) (fun k _ ↦ by split_ifs <;> positivity) hj
  have hgeom : (∑ j ∈ range (N+1), (2:ℝ)^j) ≤ 2*2^N := by
    rw [geom_sum_eq (by norm_num : (2:ℝ) ≠ 1),pow_succ]
    linarith
  calc
    _ ≤ _ := hc.trans (sum_le_sum (fun j _ ↦ hband j))
    _ = 4*A/L * (∑ j ∈ range (N+1), (1/2)^j) +
        4*B*L * (∑ j ∈ range (N+1), 2^j) := by simp only [sum_add_distrib, mul_sum]
    _ ≤ (4*A/L)*2 + (4*B*L)*(2*2^N) :=
      add_le_add (mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity))
        (mul_le_mul_of_nonneg_left hgeom (by positivity))
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left ((le_div_iff₀ hL).mp hN) hB
      linear_combination 8 * h

/-- Budget for marks outside the few very large places after globally truncating
one role. At a place with `b < β a`, use the other pair count `b*c`, and otherwise
use the square energy of `b`. No bound on the size or weights of the third role. -/
theorem off_heavy (S : Finset P) (a b c m : P → ℝ) {A B d β s U : ℝ}
    (hd : 0 ≤ d) (hb : 0 < β) (hs : 0 < s) (hU : β*s ≤ U) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : ∀ p ∈ S, s ≤ a p) (hbn : ∀ p ∈ S, 0 ≤ b p) (hc : ∀ p ∈ S, 0 ≤ c p)
    (hm : ∀ p ∈ S, m p ≤ d*a p*b p ∧ m p ≤ d*b p*c p)
    (ht : ∀ h : ℝ, β*s ≤ h → ((S.filter (fun p ↦ h ≤ b p)).card : ℝ) ≤ A/h^3+B/h) :
    (∑ p ∈ S with b p ≤ U, m p) ≤
      d*β*(∑ p ∈ S, a p*c p) + (d/β) * (8*A/(β*s) + 8*B*U) := by
  classical
  have hp (p : P) (hp : p ∈ S) : (if b p ≤ U then m p else 0) ≤
      d*β * (a p*c p) + d/β * (if β*s ≤ b p ∧ b p ≤ U then b p^2 else 0) := by
    have han := hs.le.trans (ha p hp)
    have hcn := hc p hp
    have hbb := hbn p hp
    split_ifs with hu hv hv
    · by_cases h : b p ≤ β*a p
      · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hd) hcn
        have hn : 0 ≤ d/β * b p ^ 2 := by positivity
        linarith [(hm p hp).2]
      · have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          ((le_div_iff₀ hb).mpr (by linarith : a p * β ≤ b p)) hd) hbb
        have hn : 0 ≤ d*β*(a p*c p) := by positivity
        have heq : d*(b p/β)*b p = d/β * b p^2 := by ring
        rw [heq] at hh
        linarith [(hm p hp).1]
    · have h : b p ≤ β*a p := (lt_of_not_ge (fun hz ↦ hv ⟨hz,hu⟩)).le.trans
          (mul_le_mul_of_nonneg_left (ha p hp) hb.le)
      have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hd) hcn
      linarith [(hm p hp).2]
    · positivity
    · positivity
  rw [sum_filter]
  calc
    _ ≤ _ := sum_le_sum hp
    _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
    _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
      (truncated_energy S b (mul_pos hb hs) hU hA hB ht) (div_nonneg hd hb.le))

private lemma layers (S : Finset I) (w : I → ℕ) (T : ℕ) (h : ∀ i ∈ S, w i ≤ T) :
    ∑ j ∈ range T, (S.filter (fun i ↦ j < w i)).card = ∑ i ∈ S, w i := by
  classical
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun i hi ↦ ?_)
  have he : (range T).filter (· < w i) = range (w i) := by
    ext j
    simp only [mem_filter, mem_range, and_iff_right_iff_imp]
    have := h i hi
    omega
  rw [sum_boole,he,card_range,Nat.cast_id]

private lemma holder23 (s : Finset I) (f : I → ℝ) (h : ∀ i ∈ s, 0 ≤ f i) :
    ∑ i ∈ s, (f i)^(2/3:ℝ) ≤ (s.card:ℝ)^(1/3:ℝ) * (∑ i ∈ s, f i)^(2/3:ℝ) := by
  have hpq : (3:ℝ).HolderConjugate (3/2) := Real.holderConjugate_iff.mpr (by norm_num)
  have hh := Real.inner_le_Lp_mul_Lq_of_nonneg s (f := fun _ ↦ 1) (g := fun i ↦ (f i)^(2/3:ℝ))
    hpq (fun _ _ ↦ zero_le_one) (fun i hi ↦ Real.rpow_nonneg (h i hi) _)
  have hw : ∀ i ∈ s, ((f i)^(2/3:ℝ))^(3/2:ℝ) = f i := fun i hi ↦ by
    rw [← Real.rpow_mul (h i hi)]; norm_num
  simpa [sum_congr rfl hw, show 1 / (3 / 2 : ℝ) = 2 / 3 by norm_num] using hh

/-- Layering the lines converts the *unweighted* Szemerédi--Trotter inequality to
a weighted inequality. The real/complex geometric input is a hypothesis on the
ordinary incidence counts of subsets, not an assumption about a weighted family. -/
theorem weighted_incidence (Q : Finset P) (S : Finset I) (r : P → I → Prop) [DecidableRel r]
    (w : I → ℕ) (T : ℕ) (hw : ∀ i ∈ S, w i ≤ T) (C : ℝ) (hC : 0 ≤ C)
    (hST : ∀ X ⊆ S, (∑ p ∈ Q, ((X.filter (r p)).card : ℝ)) ≤
      C*((Q.card:ℝ)^(2/3:ℝ)*(X.card:ℝ)^(2/3:ℝ) + Q.card + X.card)) :
    (∑ p ∈ Q, ∑ i ∈ S with r p i, (w i:ℝ)) ≤ C*((Q.card:ℝ)^(2/3:ℝ) *
      ((T:ℝ)^(1/3:ℝ)*(∑ i ∈ S,(w i:ℝ))^(2/3:ℝ)) + T*Q.card + ∑ i ∈ S,(w i:ℝ)) := by
  classical
  let X (j : ℕ) := S.filter (fun i ↦ j < w i)
  have htot : ∑ j ∈ range T, ((X j).card:ℝ) = ∑ i ∈ S, (w i:ℝ) := by
    exact_mod_cast layers S w T hw
  have hweight := holder23 (range T) (fun j ↦ ((X j).card:ℝ)) (fun _ _ ↦ Nat.cast_nonneg _)
  rw [htot,card_range] at hweight
  have hline (p : P) : (∑ i ∈ S with r p i, (w i:ℝ)) = ∑ j ∈ range T, (((X j).filter (r p)).card:ℝ) := by
    have hh := (layers (S.filter (r p)) w T (fun i hi ↦ hw i (mem_filter.mp hi).1)).symm
    exact_mod_cast (by simpa [X,filter_filter,and_comm] using hh : (∑ i ∈ S with r p i, w i) = _)
  calc
    _ = ∑ j ∈ range T, ∑ p ∈ Q, (((X j).filter (r p)).card:ℝ) := by simp_rw [hline]; rw [sum_comm]
    _ ≤ ∑ j ∈ range T, C*((Q.card:ℝ)^(2/3:ℝ)*((X j).card:ℝ)^(2/3:ℝ) + Q.card + (X j).card) :=
      sum_le_sum (fun j _ ↦ hST (X j) (filter_subset ..))
    _ = C * ((Q.card:ℝ)^(2/3:ℝ) * (∑ j ∈ range T, ((X j).card:ℝ)^(2/3:ℝ)) +
           T*Q.card + ∑ i ∈ S, (w i:ℝ)) := by
      simp only [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,htot]
    _ ≤ _ := by gcongr

private lemma cube23 (x : ℝ) (h : 0 ≤ x) : (x^(2/3:ℝ))^3 = x^2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num

private lemma cube13 (x : ℝ) (h : 0 ≤ x) : (x^(1/3:ℝ))^3 = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul h]; norm_num

/-- A cubic rich-point tail for line weights `≤T`. Applies to any incidence system
provided the unweighted bound holds for its restrictions. -/
theorem weighted_tail (P₀ : Finset P) (S : Finset I) (r : P → I → Prop) [DecidableRel r]
    (w : I → ℕ) (T : ℕ) (hw : ∀ i ∈ S, w i ≤ T) (C : ℝ) (hC : 0 ≤ C)
    (hST : ∀ Q ⊆ P₀, ∀ X ⊆ S, (∑ p ∈ Q, ((X.filter (r p)).card : ℝ)) ≤
      C*((Q.card:ℝ)^(2/3:ℝ)*(X.card:ℝ)^(2/3:ℝ) + Q.card + X.card))
    (h : ℝ) (hh : 0 < h) (hT : 4*C*T ≤ h) :
    ((P₀.filter (fun p ↦ h ≤ ∑ i ∈ S with r p i, (w i : ℝ))).card : ℝ) ≤
      (4*C)^3*T*(∑ i ∈ S,(w i:ℝ))^2/h^3 + 4*C*(∑ i ∈ S,(w i:ℝ))/h := by
  classical
  let Q := P₀.filter (fun p ↦ h ≤ ∑ i ∈ S with r p i, (w i : ℝ))
  let n : ℝ := ∑ i ∈ S,(w i:ℝ)
  have hn : 0 ≤ n := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  let z : ℝ := Q.card
  have hz : 0 ≤ z := Nat.cast_nonneg _
  change z ≤ (4*C)^3*T*n^2/h^3 + 4*C*n/h
  rcases hz.eq_or_lt with hzero|hz
  · rw [← hzero]; positivity
  let b := z^(2/3:ℝ) * ((T:ℝ)^(1/3:ℝ)*n^(2/3:ℝ))
  have he : h*z ≤ C*(b + T*z + n) := calc
    _ = ∑ _p ∈ Q,h := by simp [z,mul_comm]
    _ ≤ ∑ p ∈ Q, ∑ i ∈ S with r p i, (w i:ℝ) := sum_le_sum fun _ hp ↦ (mem_filter.mp hp).2
    _ ≤ _ := weighted_incidence Q S r w T hw C hC (hST Q (filter_subset ..))
  have hT' := mul_le_mul_of_nonneg_right hT hz.le
  by_cases hlow : h*z ≤ 4*C*n
  · exact (le_add_of_nonneg_left (by positivity : 0 ≤ (4*C)^3*T*n^2/h^3)).trans'
      ((le_div_iff₀ hh).mpr (by linarith only [hlow]))
  · have hhigh : h*z ≤ 4*C*b := by
      push Not at hlow
      nlinarith only [he,hT',hlow,mul_nonneg hh.le hz.le]
    have hc := pow_le_pow_left₀ (mul_nonneg hh.le hz.le) hhigh 3
    have h3 : h^3*z^3 ≤ (4*C)^3 * (z^2*((T:ℝ)*n^2)) := by
      simpa only [b,mul_pow,cube23 z hz.le,cube13 T (Nat.cast_nonneg T),cube23 n hn] using hc
    have hk : z*h^3 ≤ (4*C)^3*T*n^2 := by
      apply (mul_le_mul_iff_left₀ (pow_pos hz 2)).mp
      calc _ = h^3*z^3 := by ring
           _ ≤ _ := h3
           _ = _ := by ring
    exact ((le_div_iff₀ (pow_pos hh 3)).mpr hk).trans (le_add_of_nonneg_right (by positivity))

end Erdos104.OrchardLock
