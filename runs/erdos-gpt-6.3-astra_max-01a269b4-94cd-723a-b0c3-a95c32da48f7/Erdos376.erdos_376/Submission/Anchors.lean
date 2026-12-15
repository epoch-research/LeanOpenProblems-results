import Submission.Fibers

/-! # Simultaneous recurrence from fixed digit offsets -/

namespace Erdos376

/-- A compatible system of nonnegative representatives modulo the powers of `p`. -/
def Compatible (p : ℕ) (W : ℕ → ℕ) : Prop := ∀ i j : ℕ, i ≤ j → W j % p^i = W i

/-- Adding `d` to the fixed digit offset `W` gives an admissible word. -/
def Accepts (p : ℕ) (W : ℕ → ℕ) (d : ℕ) : Prop :=
  ∀ i : ℕ, 2*((W i + d) % p^i) < p^i

theorem accepts_zero_iff (p d : ℕ) : Accepts p (fun _ => 0) d ↔ Low p d := by
  simp only [Accepts,zero_add,low_iff_mod]

/-- Concatenate a legal block to a shorter legal word. -/
theorem Block.append {p i j x y : ℕ} (hp : 0 < p) (e : i ≤ j)
    (hx : x < p^i) (hx' : Low p x) (hy : Block p i j y) :
    x+y < p^j ∧ Low p (x+y) := by
  obtain ⟨h,h₁,h₂⟩ := hy
  let t := y / p^i
  have ht : y = p^i*t := (Nat.mul_div_cancel' h).symm
  have hl : Low p t := by
    intro a
    unfold t
    rw [Nat.div_div_eq_div_mul, ← pow_add]
    exact h₂ _
  rw [ht]
  refine ⟨?_, low_append hp hl hx' hx⟩
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le e
  rw [ht,pow_add] at h₁
  have hlt := Nat.lt_of_mul_lt_mul_left h₁
  rw [pow_add]
  exact lt_of_lt_of_le (show x+p^i*t < p^i*(t+1) by rw [mul_add,mul_one]; omega)
    (Nat.mul_le_mul_left _ hlt)

private def ends : ℕ → ℕ
  | 0 => 0
  | j+1 => 1003*(ends j+1)

private theorem ends_ge (i : ℕ) : i ≤ ends i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => rw [ends]; omega

private def anchor (p : ℕ) (f : ℕ → ℕ) (i : ℕ) :=
  (∑ j ∈ Finset.range i, f j) % p^i

private theorem anchor_eq {p : ℕ} {f : ℕ → ℕ} (hf : ∀ i, p^(ends i) ∣ f i)
    (i j : ℕ) (h : i ≤ j) :
    anchor p f i = (∑ k ∈ Finset.range j, f k) % p^i := by
  induction j, h using Nat.le_induction with
  | base => rfl
  | succ j h ih =>
    have hd := dvd_trans (Nat.pow_dvd_pow p (h.trans (ends_ge j))) (hf j)
    rw [Finset.sum_range_succ, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, add_zero, Nat.mod_mod]
    exact ih

private theorem compatible_anchor {p : ℕ} {f : ℕ → ℕ} (hf : ∀ i, p^(ends i) ∣ f i) :
    Compatible p (anchor p f) := by
  intro i j h
  rw [anchor_eq hf i j h]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p h)

private theorem accepts_sum {p : ℕ} (hp : 0 < p) {f g : ℕ → ℕ}
    (hf : ∀ i, p^(ends i) ∣ f i)
    (hg : ∀ i, Block p (ends i) (ends (i+1)) (f i + g i))
    (m : ℕ) (h : ∀ i, m ≤ i → g i = 0) :
    Accepts p (anchor p f) (∑ i ∈ Finset.range m, g i) := by
  have hall (j : ℕ) : (∑ i ∈ Finset.range j, (f i + g i)) < p^(ends j) ∧
      Low p (∑ i ∈ Finset.range j, (f i + g i)) := by
    induction j with
    | zero =>
      rw [Finset.range_zero, Finset.sum_empty]
      exact ⟨pow_pos hp _,low_single (by omega)⟩
    | succ j ih =>
      rw [Finset.sum_range_succ]
      exact Block.append hp (by rw [ends]; omega) ih.1 ih.2 (hg j)
  have stable (j : ℕ) (hm : m ≤ j) :
      (∑ i ∈ Finset.range j, g i) = ∑ i ∈ Finset.range m, g i := by
    induction j, hm using Nat.le_induction with
    | base => rfl
    | succ j hm ih => rw [Finset.sum_range_succ, h j hm, add_zero, ih]
  intro i
  rw [anchor_eq hf i (m+i) (by omega), Nat.mod_add_mod,
    ← stable (m+i) (by omega), ← Finset.sum_add_distrib]
  exact (low_iff_mod _).mp (hall _).2 i

/-- The offsets in this predicate are fixed before any of the common increments
are chosen. -/
def Accepted (U V W : ℕ → ℕ) : Set ℕ :=
  {d | Accepts 3 U d ∧ Accepts 5 V d ∧ Accepts 7 W d}

/-- With zero offsets, infinitude is exactly the original digit problem. -/
theorem accepted_at_zero :
    Accepted (fun _ => 0) (fun _ => 0) (fun _ => 0) =
      {n : ℕ | n.centralBinom.Coprime 105} := by
  ext n
  simp only [Accepted,Set.mem_ofPred,accepts_zero_iff,coprime_105_iff]

/-- There are fixed compatible offsets in all three bases so that the
accepted set contains all finite sums chosen from a sequence of large blocks.
Each block has more than `2^(16*n)` choices in `[0,2^(1003*n))`. -/
theorem simultaneous_translated :
    ∃ U V W : ℕ → ℕ, Compatible 3 U ∧ Compatible 5 V ∧ Compatible 7 W ∧
      ∃ S : ℕ → Finset ℕ,
        (∀ i, 0 ∈ S i ∧ ∃ n > i, 2^(16*n) < (S i).card ∧ ∀ d ∈ S i, d < 2^(1003*n)) ∧
        (∀ g : ℕ → ℕ, (∀ i, g i ∈ S i) → ∀ m : ℕ, (∑ i ∈ Finset.range m, g i) ∈ Accepted U V W) := by
  choose f g h S hm hc hh using fun i => translated_blocks (ends i) (ends i+1) (by omega)
  have h₀ (i : ℕ) : Block 3 (ends i) (ends (i+1)) (f i) ∧
      Block 5 (ends i) (ends (i+1)) (g i) ∧ Block 7 (ends i) (ends (i+1)) (h i) :=
    (hh i 0 (hm i)).2
  have h₃ (i : ℕ) := (h₀ i).1.1
  have h₅ (i : ℕ) := (h₀ i).2.1.1
  have h₇ (i : ℕ) := (h₀ i).2.2.1
  refine ⟨anchor 3 f,anchor 5 g,anchor 7 h,
    compatible_anchor h₃,compatible_anchor h₅,compatible_anchor h₇,S,?_,?_⟩
  · intro i
    exact ⟨hm i,ends i+1,Nat.lt_succ_of_le (ends_ge i),hc i,fun d hd => (hh i d hd).1⟩
  · intro u hu m
    let a (i : ℕ) := if i < m then u i else 0
    have ha (i : ℕ) : a i ∈ S i := by
      unfold a
      split
      · exact hu i
      · exact hm i
    have he (i : ℕ) (hi : m ≤ i) : a i = 0 := if_neg (not_lt.mpr hi)
    have ht : ∑ i ∈ Finset.range m, u i = ∑ i ∈ Finset.range m, a i := by
      apply Finset.sum_congr rfl
      intro i hi
      exact (if_pos (Finset.mem_range.mp hi)).symm
    rw [ht]
    exact ⟨accepts_sum (by decide) h₃ (fun i => (hh i _ (ha i)).2.1) m he,
      accepts_sum (by decide) h₅ (fun i => (hh i _ (ha i)).2.2.1) m he,
      accepts_sum (by decide) h₇ (fun i => (hh i _ (ha i)).2.2.2) m he⟩

/-- In particular there are fixed offsets, themselves admissible, with
an unbounded set of simultaneous returns. -/
theorem infinite_translated :
    ∃ U V W : ℕ → ℕ, Compatible 3 U ∧ Compatible 5 V ∧ Compatible 7 W ∧
      0 ∈ Accepted U V W ∧ (Accepted U V W).Infinite := by
  obtain ⟨U,V,W,hU,hV,hW,S,hS,hg⟩ := simultaneous_translated
  have hs (i d : ℕ) (hd : d ∈ S i) : d ∈ Accepted U V W := by
    let u (j : ℕ) := if i = j then d else 0
    have hu (j : ℕ) : u j ∈ S j := by
      unfold u
      split
      · subst j
        exact hd
      · exact (hS j).1
    simpa [u] using hg u hu (i+1)
  refine ⟨U,V,W,hU,hV,hW,hs 0 0 (hS 0).1,Set.infinite_iff_exists_gt.mpr ?_⟩
  intro N
  obtain ⟨n,hn,hc,_⟩ := (hS N).2
  by_contra! h
  have hsub : S N ⊆ Finset.range (N+1) := fun d hd =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (h d (hs N d hd)))
  have := Finset.card_le_card hsub
  rw [Finset.card_range] at this
  have := Nat.lt_two_pow_self (n:=16*n)
  omega

end Erdos376
