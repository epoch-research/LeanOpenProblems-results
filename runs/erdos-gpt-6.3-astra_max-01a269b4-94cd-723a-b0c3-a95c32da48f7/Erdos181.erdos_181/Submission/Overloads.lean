import Submission.Offers

/-!
# First overloads and unassigned rows

It suffices to prevent an overload that has no earlier overload among the
labels sharing one of its contenders. A prescribed set of rows staying
active until this overload has a small joint probability.
-/

noncomputable section
namespace Erdos181.Palette
open Finset Law

variable {K M : ℕ} (p : Palette K)
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable (l : I → Fin M ↪ J)

def bidders (y : J) : Finset I := {i | y ∈ univ.map (l i)}

omit [DecidableEq I] [Fintype J] in
@[simp] lemma mem_bidders {i : I} {y : J} : i ∈ bidders l y ↔ ∃ a, l i a = y := by
  simp [bidders]

omit [Fintype J] in
lemma bid_prev (w : Seeds K I J) (y : J) : prev l w y ⊆ bidders l y :=
  fun _ hi ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hi).2.1⟩

def overflow (w : Seeds K I J) (y : J) := ¬ p.ok l w y ∧
  ∀ i ∈ prev l w y, p.ready l w i (w.1 y).val

def danger (i : I) (w : Seeds K I J) := p.ready l w i K ∨ ∃ a, p.overflow l w (l i a)

lemma ok_of_clear {w : Seeds K I J} (h : ∀ i, ¬ p.danger l i w) : ∀ y, p.ok l w y := by
  classical
  by_contra! hn
  let t := univ.filter (fun y ↦ ¬ p.ok l w y)
  have ht : t.Nonempty := by
    obtain ⟨y,hy⟩ := hn
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  obtain ⟨y,hy,hmin⟩ := exists_min_image t (fun y ↦ (w.1 y).val) ht
  have hu := (mem_filter.mp hy).2
  have hs : (prev l w y).Nonempty := by
    by_contra! he
    exact hu (by simp [ok,he,safe])
  obtain ⟨i,hi⟩ := hs
  obtain ⟨a,ha⟩ := (mem_bidders l).mp (bid_prev l w y hi)
  refine h i (.inr ⟨a,?_⟩)
  rw [ha]
  refine ⟨hu,?_⟩
  intro j hj b hb
  refine ⟨?_, by_contra fun he ↦ hb.not_ge (hmin (l j b) (mem_filter.mpr ⟨mem_univ _,he⟩))⟩
  have h₁ := (mem_filter.mp hj).2.2 b
  rwa [offer_at, if_pos hb] at h₁

lemma good_of_clear {w : Seeds K I J} (h : ∀ i, ¬ p.danger l i w) : ∀ i, p.good l w i := by
  have he := p.ok_of_clear l h
  refine fun i ↦ ⟨?_, fun _ ↦ he _⟩
  by_contra hh
  exact h i (.inl (fun a _ ↦ ⟨fun e ↦ hh ⟨a,(mem_received _).mpr e⟩,he _⟩))

def stay (M s : ℕ) := (1 - ∑ r ∈ missed s, p.hit r)^M

lemma stay_nn (M s : ℕ) : 0 ≤ p.stay M s := pow_nonneg (sub_nonneg.mpr (p.hit_bound _)) _

/-- A stage with an integer capacity `b` can only overload if `b+1` or
more of its contenders have remained active. -/
lemma over_stage {y : J} {b : ℕ} {s : Fin K} (h : (b:ℝ) * p.q s ≤ 1)
    (h' : ∀ t : Fin K, t < s → ((b+1:ℕ):ℝ) * p.q t ≤ 1) :
    (p.law I J).P (fun w ↦ p.overflow l w y ∧ w.1 y = s) ≤
      ((#(bidders l y)).choose (b+1):ℝ) * p.stay M s.val ^ (b+1) := by
  let f (S : Finset I) (w : Seeds K I J) := ∀ i ∈ S, p.ready l w i s.val
  let F := powersetCard (b+1) (bidders l y)
  refine le_trans ?_ ((P_exists (p.law I J) F f).trans ?_)
  · apply P_mono
    rintro w ⟨⟨ho,hr⟩, he⟩
    have h₀ : b+1 ≤ #(prev l w y) := by
      by_contra! hn
      apply ho
      unfold ok safe
      rw [he]
      exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (p.nonneg s)) h
    obtain ⟨S,h₁,h₂⟩ := exists_subset_card_eq h₀
    refine ⟨S,mem_powersetCard.mpr ⟨h₁.trans (bid_prev l _ _),h₂⟩, fun i hi ↦ ?_⟩
    rw [← he]
    exact hr i (h₁ hi)
  calc
    _ ≤ ∑ _ ∈ F, p.stay M s.val ^ (b+1) := by
      apply sum_le_sum
      intro S hS
      rw [← (mem_powersetCard.mp hS).2]
      exact p.prob_ready l S s.val (by rw [(mem_powersetCard.mp hS).2]; exact h')
    _ = _ := by rw [sum_const, nsmul_eq_mul, card_powersetCard]

/-- A stage allocation and a bound on the number of contenders suffice
to bound the probability of a local failure. -/
structure Budget (p : Palette K) (b : Fin K → ℕ) : Prop where
  room : ∀ s, (b s:ℝ) * p.q s ≤ 1
  earlier : ∀ s t : Fin K, t < s → (↑(b s+1):ℝ) * p.q t ≤ 1

/-- Bound using a common bound `R` on the label multiplicities. -/
def risk (M R : ℕ) (b : Fin K → ℕ) : ℝ :=
  p.stay M K + M * ∑ s, (R.choose (b s + 1):ℝ) * p.stay M s.val ^ (b s + 1)

lemma danger_bound {R : ℕ} (hr : ∀ y, #(bidders l y) ≤ R) (b : Fin K → ℕ)
    (hb : Budget p b) (i : I) : (p.law I J).P (p.danger l i) ≤ p.risk M R b := by
  have h₁ := p.prob_ready l {i} K (by simpa using (fun t _ ↦ p.le_one t :
      ∀ t : Fin K, t.val < K → p.q t ≤ 1))
  simp only [mem_singleton, forall_eq, card_singleton, pow_one] at h₁
  have h₂ (y : J) : (p.law I J).P (fun w ↦ p.overflow l w y) ≤
      ∑ s, (R.choose (b s + 1):ℝ) * p.stay M s.val ^ (b s + 1) := by
    refine le_trans ?_ ((P_exists (p.law I J) univ (fun s w ↦ p.overflow l w y ∧ w.1 y = s)).trans ?_)
    · exact P_mono fun w hw ↦ ⟨_,mem_univ _,hw,rfl⟩
    apply sum_le_sum
    intro s _
    refine (p.over_stage l (y := y) (hb.room s) (hb.earlier s)).trans ?_
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose _ (hr y)))
      (pow_nonneg (p.stay_nn ..) _)
  refine (P_or (p.law I J) (fun w ↦ p.ready l w i K) (fun w ↦ ∃ a, p.overflow l w (l i a))).trans
    (add_le_add h₁ ?_)
  refine le_trans ?_ ((P_exists (p.law I J) univ (fun a w ↦ p.overflow l w (l i a))).trans ?_)
  · exact P_mono fun _ hx ↦ by obtain ⟨a,ha⟩ := hx; exact ⟨a,mem_univ _,ha⟩
  refine (sum_le_sum (fun a _ ↦ h₂ (l i a))).trans_eq ?_
  rw [sum_const, nsmul_eq_mul,card_univ,Fintype.card_fin]

end Erdos181.Palette
