import Submission.RollCore
import Submission.Weights11
import Submission.ErdosChernoff24

/-!
# Small endpoints below the larger chart's inactive prefix

If `a < M.L s`, then `b = n-a` determines a different `M.key s b` for each
possible `a`.  Thus one may bound all these representations by activations of
distinct keys, ignoring the other summand completely.  The first-moment saving
uses the choice of the epoch's wall `M.N s = M.U s * M.L s`.
-/
noncomputable section
namespace Erdos66.Roll
open Finset
variable (M : Model)

/-- Pool ignoring the first summand's mask, slope and epoch. -/
def Model.tinyPool (n s : ℕ) : Finset (ℕ × ℕ) := by
  classical exact (antidiagonal n).filter (fun e : ℕ × ℕ =>
    e.1 < M.L s ∧ M.N s ≤ e.2 ∧ e.2 < M.N (s+1) ∧ M.raw s e.2)

def Model.tinyKeys (n s : ℕ) : Finset Key := (M.tinyPool n s).image (fun e => M.key s e.2)

lemma Model.mem_tinyPool_iff (n s : ℕ) (e : ℕ × ℕ) :
    e ∈ M.tinyPool n s ↔ e.1 + e.2 = n ∧ e.1 < M.L s ∧
      M.N s ≤ e.2 ∧ e.2 < M.N (s+1) ∧ M.raw s e.2 := by
  classical simp [tinyPool]

lemma Model.tinyPool_card_le (n s : ℕ) : (M.tinyPool n s).card ≤ M.L s := by
  refine le_trans (card_le_card_of_injOn (t := range (M.L s)) Prod.fst ?_ ?_) (card_range _).le
  · exact fun e he => mem_range.mpr ((M.mem_tinyPool_iff _ _ _).mp he).2.1
  · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
    obtain ⟨hn,-⟩ := (M.mem_tinyPool_iff _ _ _).mp hab
    obtain ⟨hn',-⟩ := (M.mem_tinyPool_iff _ _ _).mp hcd
    dsimp at hn hn' he
    exact Prod.ext he (by omega)

lemma Model.tinyKeys_card_le (n s : ℕ) : (M.tinyKeys n s).card ≤ M.L s :=
  (card_image_le).trans (M.tinyPool_card_le n s)

lemma Model.tinyKey_injOn (n s : ℕ) :
    Set.InjOn (fun e : ℕ × ℕ => M.key s e.2) (M.tinyPool n s : Set (ℕ × ℕ)) := by
  rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd he
  obtain ⟨h1,h2,-⟩ := (M.mem_tinyPool_iff _ _ _).mp hab
  obtain ⟨h1',h2',-⟩ := (M.mem_tinyPool_iff _ _ _).mp hcd
  dsimp at h1 h2 h1' h2'
  have hl : b ≡ d [MOD M.L s] := congrArg Key.lo he
  have hh : a+b ≡ c+d [MOD M.L s] := by rw [h1,h1']
  have hac : a = c := by
    have hm := Nat.ModEq.add_right_cancel hl hh
    simpa [Nat.ModEq, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h2'] using hm
  exact Prod.ext hac (by omega)

/-- Oriented upper bound, without any hypotheses on selection of old endpoints. -/
lemma Model.card_le_tinyHits (n s : ℕ) (E : Finset (ℕ × ℕ)) (on : Key → Bool)
    (hE : E ⊆ M.tinyPool n s) (hon : ∀ e ∈ E, on (M.key s e.2) = true) :
    E.card ≤ ((M.tinyKeys n s).filter (fun j => on j)).card := by
  refine card_le_card_of_injOn (fun e => M.key s e.2) ?_ ?_
  · exact fun e he => mem_filter.mpr ⟨mem_image_of_mem _ (hE he), hon e he⟩
  · exact (M.tinyKey_injOn n s).mono (by exact_mod_cast hE)

open scoped Classical in
/-- In particular selected tiny pairs in a fixed second epoch are upper bounded;
no splitting by the smaller summand's epoch or bin is needed. -/
lemma Model.tinySelected_le (n s : ℕ) (on : Key → Bool)
    (hstage : ∀ e ∈ M.tinyPool n s, M.epoch e.2 = s) :
    ((M.tinyPool n s).filter (fun e => e.1 ∈ M.selected on ∧ e.2 ∈ M.selected on)).card ≤
      ((M.tinyKeys n s).filter (fun j => on j)).card := by
  classical
  apply M.card_le_tinyHits
  · intro e he; exact (mem_filter.mp he).1
  · intro e he
    obtain ⟨hp,-,hb⟩ := mem_filter.mp he
    exact hstage e hp ▸ hb.2.2

private lemma wall_density (i s : ℕ) (hi : i ≤ s) :
    M.U i * (∏ c ∈ Ico i s, M.p c)^2 ≤ M.U s := by
  induction s, hi using Nat.le_induction with
  | base => simp
  | @succ s his ih =>
    rw [prod_Ico_succ_top his, mul_pow, ← mul_assoc]
    rw [Model.U, Model.rad, mul_pow]
    have hb := M.b_pos s
    have : 1 ≤ M.b s ^ 2 := Nat.one_le_pow 2 _ hb
    calc
      _ ≤ M.U s * (M.p s)^2 := Nat.mul_le_mul_right _ ih
      _ ≤ _ := Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_right ((M.p s)^2) this)

/-- The density reciprocal of the raw template is `den`; together with the wall
balance it gives a small activation rate relative to the inactive prefix. -/
lemma Model.tiny_scaled_rate_bound (n s b : ℕ) (ht : M.N s ≤ b) (hn : b ≤ n) :
    (M.L s : ℝ) * ((M.den s : ℝ) *
      ArchWeights.weight ((M.key s b).hi * M.U s)) ≤ Real.sqrt (Real.log (n+1 : ℝ)) := by
  let z := (b/M.U s)*M.U s
  have hlt : M.L s ≤ b / M.U s := (Nat.le_div_iff_mul_le (M.U_pos s)).mpr (by simpa [N, Nat.mul_comm] using ht)
  have hN : M.L s * M.U s ≤ z := Nat.mul_le_mul_right _ hlt
  have hz : z ≤ n := (Nat.div_mul_le_self b _).trans hn
  have hden : M.L s * M.den s ^ 2 ≤ M.U s := wall_density M (M.left s) s (M.left_le s)
  have hsq : ((M.L s:ℝ)*(M.den s:ℝ))^2 ≤ z+1 := by
    have hx := (Nat.mul_le_mul_left (M.L s) hden).trans hN
    have hx' : ((M.L s:ℝ) * ((M.L s:ℝ)*(M.den s:ℝ)^2)) ≤ z := by exact_mod_cast hx
    nlinarith
  have hpos : 0 < Real.sqrt (z + 1 : ℝ) := by positivity
  have hle : (M.L s:ℝ) * (M.den s:ℝ) ≤ Real.sqrt (z+1:ℝ) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
  have hlog : Real.sqrt (Real.log (z+1:ℝ)) ≤ Real.sqrt (Real.log (n+1:ℝ)) := by
    apply Real.sqrt_le_sqrt
    apply Real.log_le_log (by positivity)
    exact_mod_cast Nat.succ_le_succ hz
  change (M.L s:ℝ) * ((M.den s:ℝ)*(ArchWeights.a z * Real.sqrt (Real.log (z+1:ℝ)))) ≤ _
  calc
    _ = ((M.L s:ℝ)*(M.den s:ℝ)*ArchWeights.a z)*Real.sqrt (Real.log (z+1:ℝ)) := by ring
    _ ≤ 1 * Real.sqrt (Real.log (z+1:ℝ)) := by
      gcongr
      calc
        _ ≤ ((M.L s:ℝ)*(M.den s:ℝ)) * (1/Real.sqrt (z+1:ℝ)) := by
          gcongr; exact ArchWeights.a_le_invSqrt z
        _ ≤ Real.sqrt (z+1:ℝ) * (1/Real.sqrt (z+1:ℝ)) := by gcongr
        _ = _ := by field_simp
    _ ≤ _ := by simpa using hlog

/-- Unit coefficient in the ambient finite Bernoulli table. -/
def Model.tinyCoeff (n s : ℕ) (S : Finset Key) (i : S) : ℝ :=
  if (i:Key) ∈ M.tinyKeys n s then 1 else 0

lemma Model.tinyCoeff_bounds (n s : ℕ) (S : Finset Key) (i : S) :
    0 ≤ M.tinyCoeff n s S i ∧ M.tinyCoeff n s S i ≤ 1 := by
  unfold tinyCoeff; split <;> norm_num

/-- A finite table extending to a global mask counts all of the active tiny
keys with coefficient one. Only true values of the extension matter. -/
lemma Model.tinyHits_le_score (n s : ℕ) (S : Finset Key) (bits : S → Bool) (on : Key → Bool)
    (hon : ∀ j ∈ M.tinyKeys n s, on j = true → ∃ hj : j ∈ S, bits ⟨j,hj⟩ = true) :
    (((M.tinyKeys n s).filter (fun j => on j)).card : ℝ) ≤
      Bern.score (M.tinyCoeff n s S) bits := by
  classical
  let A := (M.tinyKeys n s).filter (fun j => on j)
  let C := (univ : Finset S).filter (fun i : S => (i:Key) ∈ M.tinyKeys n s ∧ bits i = true)
  have hsub : A ⊆ C.image Subtype.val := by
    intro j hj
    obtain ⟨hj',htrue⟩ := mem_filter.mp hj
    obtain ⟨hjS,hs⟩ := hon j hj' htrue
    exact mem_image.mpr ⟨⟨j,hjS⟩,mem_filter.mpr ⟨mem_univ _,hj',hs⟩,rfl⟩
  have hcard : A.card ≤ C.card := (card_le_card hsub).trans card_image_le
  calc
    _ ≤ (C.card : ℝ) := by exact_mod_cast hcard
    _ = _ := by
      dsimp [C, Bern.score, tinyCoeff]
      rw [Finset.card_filter, Nat.cast_sum]
      apply sum_congr rfl
      intro i hi
      split_ifs <;> simp_all

/-- Total expectation of all active keys opposite `a<L_s`. The assumption on
the rates holds even if clipping to `1` is active. -/
lemma Model.tinyMean_le (n s : ℕ) (S : Finset Key) (p : S → ℝ)
    (hrate : ∀ j : S, p j ≤ (M.den j.1.t : ℝ) * ArchWeights.weight (j.1.hi * M.U j.1.t)) :
    Bern.mean p (M.tinyCoeff n s S) ≤ Real.sqrt (Real.log (n+1:ℝ)) := by
  classical
  let l := Real.sqrt (Real.log (n+1:ℝ))
  let C := (univ : Finset S).filter (fun i : S => (i : Key) ∈ M.tinyKeys n s)
  have hcard : C.card ≤ M.L s := le_trans (card_le_card_of_injOn (t:=M.tinyKeys n s) Subtype.val
    (fun j hj => (mem_filter.mp hj).2) Subtype.val_injective.injOn) (M.tinyKeys_card_le ..)
  have hL : (0:ℝ) < M.L s := by exact_mod_cast M.L_pos s
  have bound j (hj : j∈C) : p j ≤ l / M.L s := by
    obtain ⟨e, he, hkey⟩ := mem_image.mp ((mem_filter.mp hj).2 : (j:Key) ∈ M.tinyKeys n s)
    obtain ⟨hab,-,hfloor,-,-⟩ := (M.mem_tinyPool_iff n s e).mp he
    rw [le_div_iff₀ hL, mul_comm]
    refine (mul_le_mul_of_nonneg_left (hrate j) hL.le).trans ?_
    rw [← hkey]; exact M.tiny_scaled_rate_bound n s e.2 hfloor (by omega)
  change _ ≤ l
  calc
    Bern.mean p (M.tinyCoeff n s S) = ∑ j ∈ C, p j := by
      dsimp [Bern.mean,tinyCoeff,C]; rw [sum_filter]; simp [mul_ite]
    _ ≤ ∑ _j ∈ C, (l/M.L s) := sum_le_sum fun j hj => bound j hj
    _ = (C.card:ℝ) * (l/M.L s) := by simp
    _ ≤ (M.L s:ℝ) * (l/M.L s) := by
      gcongr
    _ = l := by field_simp

/-- For one output and big epoch, a raw union bound is affordable: as soon as
`exp (8/ε) ≤ sqrt(log(n+1))`, the oriented tiny contribution exceeds
`ε log(n+1)` with probability at most `(n+1)^(-7)`. -/
theorem Model.tinyTail (n s : ℕ) (S : Finset Key) (p : S → ℝ) (hp : Bern.Valid p)
    (hrate : ∀ j : S, p j ≤ (M.den j.1.t : ℝ) * ArchWeights.weight (j.1.hi * M.U j.1.t))
    {ε : ℝ} (hε : 0 < ε)
    (hlarge : Real.exp (8 / ε) ≤ Real.sqrt (Real.log (n+1:ℝ))) :
    Bern.prob p (fun bits => ε * Real.log (n+1:ℝ) ≤ Bern.score (M.tinyCoeff n s S) bits) ≤
      Real.exp (-7 * Real.log (n+1:ℝ)) := by
  let x := Real.log (n+1:ℝ)
  have hx : 0 ≤ x := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have hs : 0 ≤ 8 / ε := by positivity
  calc
    _ ≤ Bern.prob p (fun bits => (8/ε) * (ε*x) ≤ (8/ε) * Bern.score (M.tinyCoeff n s S) bits) := by
      apply Bern.prob_mono hp; exact fun bits hb => mul_le_mul_of_nonneg_left hb hs
    _ ≤ _ := (Bern.tail hp (by norm_num : 0 < (1:ℝ)) (M.tinyCoeff_bounds n s S) (8/ε) (ε*x)).trans ?_
  apply Real.exp_le_exp.mpr
  have hm := M.tinyMean_le n s S p hrate
  have hex : 0 ≤ Bern.psi 1 (8/ε) := Bern.psi_nonneg zero_le_one hs
  have hz : Bern.psi 1 (8/ε) ≤ Real.sqrt x := by simp [Bern.psi]; linarith
  have hmu : Bern.psi 1 (8/ε) * Bern.mean p (M.tinyCoeff n s S) ≤ x := by
    calc
      _ ≤ Bern.psi 1 (8/ε) * Real.sqrt x := mul_le_mul_of_nonneg_left hm hex
      _ ≤ Real.sqrt x * Real.sqrt x := mul_le_mul_of_nonneg_right hz (Real.sqrt_nonneg _)
      _ = x := Real.mul_self_sqrt hx
  change _ - _ ≤ -7*x
  rw [← mul_assoc, div_mul_cancel₀ _ hε.ne']; linarith

/-- Oriented very-remote actual representations, without a stage restriction
or a further cut: the small endpoint is the *first* one. -/
def Model.tinyActual (n : ℕ) (on : Key → Bool) : Finset (ℕ × ℕ) := by
  classical exact (antidiagonal n).filter (fun e : ℕ × ℕ =>
    e.1 ∈ M.selected on ∧ e.2 ∈ M.selected on ∧ e.1 < M.L (M.epoch e.2))

lemma Model.tiny_two_epochs (hl : Monotone M.left) {n t : ℕ}
    (hn1 : M.N (t+1) ≤ n) (hn2 : n < M.N (t+2)) {on} {e : ℕ×ℕ}
    (he : e∈M.tinyActual n on) : M.epoch e.2 = t ∨ M.epoch e.2 = t+1 := by
  classical
  obtain ⟨hs,ha,hb,hsmall⟩ := mem_filter.mp he
  have hab : e.1 + e.2 = n := by simpa using hs
  have h0 : M.N 0 ≤ e.2 := hb.1
  have hy : M.L (M.epoch e.2) ≤ e.2 :=
    (Nat.le_mul_of_pos_left _ (M.U_pos (M.epoch e.2))).trans (M.N_epoch_le h0)
  have hd : 2*M.N t ≤ M.N (t+1) := by
    have hrad : 2 ≤ M.rad t := (by decide : 2 ≤ 4).trans (M.rad_four_le t)
    have hmul := Nat.mul_le_mul (Nat.mul_le_mul_left (M.U t) hrad) ((M.L_mono hl) (Nat.le_succ t))
    simpa [Model.N, M.U_succ, mul_left_comm, mul_comm, mul_assoc] using hmul
  by_cases ht : M.N (t+1) ≤ e.2
  · exact Or.inr (M.epoch_eq_of_mem hl ht (by change e.2 < M.N (t+2); omega))
  · exact Or.inl (M.epoch_eq_of_mem hl (by omega) (by omega))

lemma Model.tinyActual_le_two_scores (hl : Monotone M.left) {n t : ℕ}
    (hn1 : M.N (t+1) ≤ n) (hn2 : n < M.N (t+2))
    (S : Finset Key) (bits : S → Bool) (on : Key → Bool)
    (hon : ∀ s ∈ ({t,t+1}:Finset ℕ), ∀ j ∈ M.tinyKeys n s, on j = true →
      ∃ hj : j ∈ S, bits ⟨j,hj⟩ = true) :
    ((M.tinyActual n on).card : ℝ) ≤
      Bern.score (M.tinyCoeff n t S) bits + Bern.score (M.tinyCoeff n (t+1) S) bits := by
  classical
  let A s := (M.tinyActual n on).filter fun e => M.epoch e.2 = s
  have hU : M.tinyActual n on ⊆ A t ∪ A (t+1) := by
    intro e he
    rcases M.tiny_two_epochs hl hn1 hn2 he with ht|ht
    · exact mem_union_left _ (mem_filter.mpr ⟨he,ht⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨he,ht⟩)
  have hscore s (hs' : s∈({t,t+1}:Finset ℕ)) :
      ((A s).card:ℝ) ≤ Bern.score (M.tinyCoeff n s S) bits := by
    have hpool : A s ⊆ M.tinyPool n s := by
      intro e he
      obtain ⟨he,hepoch⟩ := mem_filter.mp he
      obtain ⟨h1,-,h3,h4⟩ := mem_filter.mp he
      obtain ⟨hlow,hhi⟩ := M.epoch_mem h3.1
      rw [hepoch] at hlow hhi h4
      have hraw : M.raw s e.2 := hepoch ▸ h3.2.1
      exact (M.mem_tinyPool_iff ..).mpr ⟨by simpa using h1,h4,hlow,hhi,hraw⟩
    have hon' e (he : e∈A s) : on (M.key s e.2) = true := by
      obtain ⟨he,hstage⟩ := mem_filter.mp he
      have hsel : e.2 ∈ M.selected on := (mem_filter.mp he).2.2.1
      exact hstage ▸ hsel.2.2
    refine le_trans ?_ (M.tinyHits_le_score n s S bits on (hon s hs'))
    exact_mod_cast M.card_le_tinyHits n s (A s) on hpool hon'
  have hc := (card_le_card hU).trans (card_union_le _ _)
  exact (Nat.cast_le.mpr hc).trans (by push_cast; exact add_le_add (hscore t (by simp)) (hscore (t+1) (by simp)))

/-- Finite table, no conditioning, no per-bin splitting. -/
theorem Model.tinyActual_tail (hl : Monotone M.left) {n t : ℕ}
    (hn1 : M.N (t+1) ≤ n) (hn2 : n < M.N (t+2))
    (S : Finset Key) (p : S → ℝ) (hp : Bern.Valid p)
    (hrate : ∀ j : S, p j ≤ (M.den j.1.t : ℝ) * ArchWeights.weight (j.1.hi * M.U j.1.t))
    (on : (S → Bool) → Key → Bool)
    (hon : ∀ bits, ∀ s ∈ ({t,t+1}:Finset ℕ), ∀ j ∈ M.tinyKeys n s, on bits j = true →
      ∃ hj : j ∈ S, bits ⟨j,hj⟩ = true)
    {ε : ℝ} (hε : 0 < ε)
    (hlarge : Real.exp (8 / ε) ≤ Real.sqrt (Real.log (n+1:ℝ))) :
    Bern.prob p (fun bits => 2*ε * Real.log (n+1:ℝ) ≤ ((M.tinyActual n (on bits)).card:ℝ)) ≤
      2*Real.exp (-7 * Real.log (n+1:ℝ)) := by
  classical
  let E := fun (i : Bool) (bits : S → Bool) =>
    ε * Real.log (n+1:ℝ) ≤ Bern.score (M.tinyCoeff n (if i then t+1 else t) S) bits
  have hP (i:Bool) : Bern.prob p (E i) ≤ Real.exp (-7 * Real.log (n+1:ℝ)) := M.tinyTail n _ S p hp hrate hε hlarge
  calc
    _ ≤ Bern.prob p (fun bits => ∃ i, E i bits) := by
      refine Bern.prob_mono hp ?_; intro bits hx
      have h := M.tinyActual_le_two_scores hl hn1 hn2 S bits (on bits) (hon bits)
      by_cases h1 : E false bits
      · exact ⟨false,h1⟩
      · refine ⟨true,?_⟩; dsimp [E] at h1 ⊢; push Not at h1; linarith
    _ ≤ ∑ i, Bern.prob p (E i) := Bern.prob_exists_le_sum hp E
    _ ≤ _ := by
      calc
        _ ≤ ∑ _i : Bool, Real.exp (-7 * Real.log (n+1:ℝ)) := sum_le_sum (fun i _ => hP i)
        _ = _ := by simp

end Erdos66.Roll
