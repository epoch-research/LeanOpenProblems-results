import Submission.Palette

/-!
# Comparing offers to independent tickets

The probability of a prescribed family of missed offers is bounded by
the independent probability, even though the stage of a label is shared
between all its contenders. Prescribing a positive offer can cost a small
extra factor, since it precludes competing offers at that label.
-/

noncomputable section
namespace Erdos181
open Law Finset

lemma sum_product_bound {I : Type} (t : Finset I) (f : I → ℝ)
    (h : ∀ i ∈ t, 0 ≤ f i) (h' : ∀ i ∈ t, f i ≤ 1) :
    1 - ∑ i ∈ t, f i ≤ ∏ i ∈ t, (1 - f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    have hh := h i (mem_insert_self ..)
    have hh' := h' i (mem_insert_self ..)
    have hl j (hj : j ∈ t) := h j (mem_insert_of_mem hj)
    rw [prod_insert hi, sum_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih hl
      (fun j hj ↦ h' j (mem_insert_of_mem hj))) (sub_nonneg.mpr hh'))
    nlinarith [mul_nonneg hh (sum_nonneg hl)]

namespace Palette
variable {K M : ℕ} (p : Palette K) {I J : Type} [Fintype I] [DecidableEq I]

/-- Require a particular offer, or forbid an offer at some stages. -/
inductive Request (K : ℕ) where
  | hit : Fin K → Request K
  | skip : Finset (Fin K) → Request K

def price (c : ℝ) : Request K → ℝ
  | .hit r => c * p.hit r
  | .skip D => 1 - ∑ r ∈ D, p.hit r

lemma hit_bound (D : Finset (Fin K)) : ∑ r ∈ D, p.hit r ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦ p.hit_nonneg i).trans p.sum_hit

lemma price_nonneg {c : ℝ} (hc : 0 ≤ c) (r : Request K) : 0 ≤ p.price c r := by
  cases r with
  | hit s => exact mul_nonneg hc (p.hit_nonneg s)
  | skip D => exact sub_nonneg.mpr (p.hit_bound D)

def obey (i : I) (s : Fin K) (u : Finset I) (o : Option I) : Request K → Prop
  | .hit r => s = r ∧ o = some i
  | .skip D => s ∈ D → i ∈ u ∧ o ≠ some i ∧ p.safe s u

/-- Worst case over the possible sets of active contenders at this label. -/
def charge (S : Finset I) (r : I → Request K) (s : Fin K) : ℝ :=
  univ.sup' univ_nonempty fun u ↦
    (p.draw s u).P fun o ↦ ∀ i ∈ S, p.obey i s u o (r i)

lemma charge_bound (S : Finset I) (r : I → Request K) (s : Fin K) (u : Finset I) :
    (p.draw s u).P (fun o ↦ ∀ i ∈ S, p.obey i s u o (r i)) ≤ p.charge S r s :=
  le_sup' (f := fun u ↦ (p.draw s u).P fun o ↦ ∀ i ∈ S, p.obey i s u o (r i)) (mem_univ _)

lemma skip_charge (S : Finset I) (r : I → Request K) (D : I → Finset (Fin K))
    (hr : ∀ i ∈ S, r i = .skip (D i))
    (hs : ∀ s, (#{i ∈ S | s ∈ D i}:ℝ) * p.q s ≤ 1) (s : Fin K) :
    p.charge S r s ≤ 1 - ∑ i ∈ S, if s ∈ D i then p.q s else 0 := by
  let T := S.filter (fun i ↦ s ∈ D i)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hn : 0 ≤ 1 - (#T:ℝ) * p.q s := sub_nonneg.mpr (hs s)
  apply sup'_le
  intro u _
  change (p.draw _ _).P _ ≤ 1 - (#T:ℝ) * p.q s
  by_cases hp : 0 < (p.draw s u).P (fun o ↦ ∀ i ∈ S, p.obey i s u o (r i))
  case neg => exact (le_of_not_gt hp).trans hn
  obtain ⟨o,_,ho⟩ := exists_of_pos hp
  have ht (i) (hi : i ∈ T) := show i ∈ u ∧ o ≠ some i ∧ p.safe s u from by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hi
    have h₃ := ho i h₁
    rw [hr i h₁] at h₃
    exact h₃ h₂
  rcases T.eq_empty_or_nonempty with ht' | ⟨i, hi⟩
  · rw [ht', card_empty, Nat.cast_zero, zero_mul, sub_zero]; exact P_le_one _ _
  rw [← p.draw_skip s u T (fun j hj ↦ (ht j hj).1) (ht i hi).2.2]
  apply P_mono
  intro a ha j hj
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hj
  have h₃ := ha j h₁
  rw [hr j h₁] at h₃
  exact (h₃ h₂).2.1

lemma skip_avg (S : Finset I) (r : I → Request K) (D : I → Finset (Fin K))
    (hr : ∀ i ∈ S, r i = .skip (D i))
    (hs : ∀ s, (#{i ∈ S | s ∈ D i}:ℝ) * p.q s ≤ 1) (c : ℝ) :
    p.stage.E (p.charge S r) ≤ ∏ i ∈ S, p.price c (r i) := by
  refine (E_le (p.skip_charge S r D hr hs)).trans ?_
  have he (i : I) : p.stage.E (fun s ↦ if s ∈ D i then p.q s else 0) =
      ∑ s ∈ D i, p.hit s := by
    simp only [E, mul_ite, mul_zero, ← sum_filter, filter_mem_eq_inter, univ_inter, hit]
  rw [E_sub, E_const, E_sum p.stage S (fun i s ↦ if s ∈ D i then p.q s else 0)]
  simp only [he]
  exact (sum_product_bound S (fun i ↦ ∑ s ∈ D i, p.hit s)
    (fun _ _ ↦ sum_nonneg fun _ _ ↦ p.hit_nonneg _) (fun i _ ↦ p.hit_bound _)).trans_eq
    (prod_congr rfl (fun i hi ↦ by rw [hr i hi, price]))

lemma hit_avg (S : Finset I) (r : I → Request K) {i : I} (hi : i ∈ S) {t : Fin K}
    (ht : r i = .hit t) : p.stage.E (p.charge S r) ≤ p.hit t := by
  have hb (s : Fin K) : p.charge S r s ≤ if s = t then p.q s else 0 := by
    apply sup'_le
    intro u _
    by_cases e : s = t
    · rw [if_pos e]
      calc
        _ ≤ (p.draw s u).P (fun o ↦ o = some i) := by
          apply P_mono
          intro o ho
          have h := ho i hi
          rw [ht] at h
          exact h.2
        _ ≤ p.q s := by
          rw [P_eq, draw_mass]
          split; exact le_rfl; exact p.nonneg _
    · rw [if_neg e, ← P_false (p.draw s u)]
      apply P_mono
      intro o ho
      have h := ho i hi
      rw [ht] at h
      exact e h.1
  exact (E_le (μ := p.stage) hb).trans_eq (by simp [E, hit])

lemma avg (S : Finset I) (r : I → Request K) {a c : ℝ}
    (ha : ∀ t, p.q t ≤ a) (hs : (#S : ℝ) * a < 1) (hc : 1 ≤ c * (1 - #S * a)) :
    p.stage.E (p.charge S r) ≤ ∏ i ∈ S, p.price c (r i) := by
  have hap : 0 ≤ a := by
    have := p.stage.total
    obtain ⟨t⟩ : Nonempty (Fin K) := by
      by_contra! h
      simp at this
    exact (p.nonneg t).trans (ha _)
  have hcp : 0 ≤ c := le_of_not_gt fun h ↦ by
    have hn := mul_nonpos_of_nonpos_of_nonneg h.le (sub_nonneg.mpr hs.le)
    linarith
  by_cases h : ∃ i ∈ S, ∃ t, r i = .hit t
  · obtain ⟨i,hi,t,ht⟩ := h
    by_cases h' : ∃ j ∈ S.erase i, ∃ s, r j = .hit s
    · obtain ⟨j,hj,s,hj'⟩ := h'
      have hz : p.stage.E (p.charge S r) ≤ 0 := by
        apply E_bound
        intro k
        apply sup'_le
        intro u _
        rw [← P_false (p.draw k u)]
        apply P_mono
        intro o ho
        have hi' := ho i hi
        have hh := ho j (mem_erase.mp hj).2
        rw [ht] at hi'
        rw [hj'] at hh
        exact (mem_erase.mp hj).1 (Option.some.inj (hh.2.symm.trans hi'.2))
      exact hz.trans (prod_nonneg fun i _ ↦ price_nonneg p hcp (r i))
    refine (hit_avg p S r hi ht).trans ?_
    rw [← mul_prod_erase _ _ hi, ht, price, mul_comm c, mul_assoc]
    refine le_mul_of_one_le_right (p.hit_nonneg _) (hc.trans (mul_le_mul_of_nonneg_left ?_ hcp))
    have ha1 : a ≤ 1 := by
      have h1 : (1:ℝ) ≤ #S := by exact_mod_cast card_pos.mpr (show S.Nonempty from ⟨_,hi⟩)
      nlinarith
    calc
      _ ≤ 1 - ∑ _ ∈ S.erase i, a := by
        rw [sum_const, nsmul_eq_mul]
        exact sub_le_sub_left (mul_le_mul_of_nonneg_right
          (Nat.cast_le.mpr (card_erase_le ..)) hap) _
      _ ≤ _ := (sum_product_bound _ (fun _ ↦ a) (fun _ _ ↦ hap) (fun _ _ ↦ ha1)).trans <| by
        apply prod_le_prod (fun _ _ ↦ sub_nonneg.mpr ha1)
        intro j hj
        cases he : r j with
        | hit t => exact False.elim (h' ⟨_,hj,_,he⟩)
        | skip D =>
          rw [price]
          apply sub_le_sub_left
          refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ ↦
            p.hit_nonneg i).trans ?_
          exact E_bound (μ := p.stage) ha
  · push Not at h
    let D (i : I) := match r i with
      | .hit _ => ∅
      | .skip D => D
    apply skip_avg p S r D
    · intro i hi
      unfold D
      cases he : r i with
      | hit s => exact False.elim (h i hi s he)
      | skip D => rfl
    · intro s
      exact (mul_le_mul (Nat.cast_le.mpr (card_filter_le ..)) (ha s)
        (p.nonneg s) (by positivity)).trans hs.le

end Palette
end Erdos181
