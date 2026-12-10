import Submission.SweepInversions
import Submission.SweepMarks
import Submission.TieOrder
noncomputable section
namespace Erdos104.RankSweep
open Finset Set
attribute [local instance low] Classical.propDecidable
private theorem incidence_cap {ι α : Type*} [DecidableEq α] (s : Finset ι) (A : Finset α) (F : ι → Finset α)
    {k : ℕ} (hs : ∀ i ∈ s, F i ⊆ A) (hf : ∀ a ∈ A, (s.filter fun t => a ∈ F t).card ≤ k) :
    ∑ i ∈ s, (F i).card ≤ k*A.card := by
  classical
  calc ∑ i ∈ s, (F i).card = ∑ i ∈ s, (A.bipartiteAbove (fun t x => x ∈ F t) i).card := by
         apply sum_congr rfl; intro i hi
         congr 1; ext x; rw [mem_bipartiteAbove]
         exact ⟨fun h => ⟨hs i hi h,h⟩, fun h => h.2⟩
       _ = ∑ a ∈ A, (s.filter fun t => a ∈ F t).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
       _ ≤ ∑ _a ∈ A, k := sum_le_sum hf
       _ = _ := by simp [Nat.mul_comm]
structure Sample (α : Type*) (n k : ℕ) where
  ids : Finset α
  x : ℕ → ℝ
  order : StrictMonoOn x (Set.Iio n)
  dom : α → Set ℝ
  ord : ∀ i ∈ ids, (dom i).OrdConnected
  h : α → ℝ → ℝ
  cont : ∀ i ∈ ids, ContinuousOn (h i) (dom i)
  ties : ∀ i ∈ ids, ∀ j ∈ ids, i ≠ j → ∃ Q : Finset ℝ, Q.card ≤ k ∧
    ∀ z ∈ dom i, z ∈ dom j → h i z = h j z → z ∈ Q
namespace Sample
variable {α : Type*} {n k : ℕ} (P : Sample α n k)
def active (t : ℕ) : Finset α := P.ids.filter fun i => P.x t ∈ P.dom i
@[simp] theorem mem_active {t : ℕ} {i : α} : i ∈ P.active t ↔ i ∈ P.ids ∧ P.x t ∈ P.dom i := mem_filter
private theorem between {i : α} {a b t : ℕ} (hat : a ≤ t) (htb : t ≤ b) (hbn : b < n)
    (ha : i ∈ P.active a) (hb : i ∈ P.active b) : i ∈ P.active t := by
  obtain ⟨hi,hm⟩ := P.mem_active.mp ha
  refine P.mem_active.mpr ⟨hi, (P.ord i hi).out hm (P.mem_active.mp hb).2 ?_⟩
  exact ⟨P.order.monotoneOn (hat.trans_lt (htb.trans_lt hbn)) (htb.trans_lt hbn) hat,
    P.order.monotoneOn (htb.trans_lt hbn) hbn htb⟩
theorem count_changes : ∑ t ∈ range (n-1), ((P.active t \ P.active (t+1)).card +
    (P.active (t+1) \ P.active t).card) ≤ 2*P.ids.card := by
  have deaths (i : α) {t s : ℕ} (ht : t < n-1) (hs : s < n-1)
      (hdt : i ∈ P.active t \ P.active (t+1)) (hds : i ∈ P.active s \ P.active (s+1)) : ¬t<s := by
    intro h
    exact (mem_sdiff.mp hdt).2 (P.between (Nat.le_succ _) h (by omega) (mem_sdiff.mp hdt).1 (mem_sdiff.mp hds).1)
  have births (i : α) {t s : ℕ} (ht : t < n-1) (hs : s < n-1)
      (hbt : i ∈ P.active (t+1) \ P.active t) (hbs : i ∈ P.active (s+1) \ P.active s) : ¬t<s := by
    intro h
    exact (mem_sdiff.mp hbs).2 (P.between h (Nat.le_succ _) (by omega) (mem_sdiff.mp hbt).1 (mem_sdiff.mp hbs).1)
  rw [sum_add_distrib]
  have aux (d : ℕ → Finset α) (hsub : ∀t, d t ⊆ P.ids)
      (h : ∀ i {t s}, t < n-1 → s < n-1 → i ∈ d t → i ∈ d s → ¬t<s) :
      ∑ t ∈ range (n-1), (d t).card ≤ P.ids.card := by
    refine (incidence_cap _ _ d (k:=1) (fun t _ => hsub t) (fun i _ => card_le_one.mpr ?_)).trans_eq (Nat.one_mul _)
    intro t ht s hs
    obtain ⟨ht,ht'⟩ := mem_filter.mp ht; obtain ⟨hs,hs'⟩ := mem_filter.mp hs
    exact le_antisymm (not_lt.mp (h i (mem_range.mp hs) (mem_range.mp ht) hs' ht'))
      (not_lt.mp (h i (mem_range.mp ht) (mem_range.mp hs) ht' hs'))
  exact (Nat.add_le_add (aux _ (fun _ _ hi => (P.mem_active.mp (mem_sdiff.mp hi).1).1) deaths)
    (aux _ (fun _ _ hi => (P.mem_active.mp (mem_sdiff.mp hi).1).1) births)).trans_eq (two_mul P.ids.card).symm
private theorem cover_intervals (s : Finset ℕ) (hs : s ⊆ range (n-1)) (Q : Finset ℝ)
    (hq : ∀ t ∈ s, ∃ u ∈ Q, u ∈ Set.Icc (P.x t) (P.x (t+1))) : s.card ≤ 2*Q.card := by
  let f (t : ℕ) : ℝ := if h : t ∈ s then (hq t h).choose else 0
  have hf t (ht : t ∈ s) : f t ∈ Q ∧ f t ∈ Set.Icc (P.x t) (P.x (t+1)) := by
    simpa only [f,dif_pos ht] using (hq t ht).choose_spec
  apply card_le_mul_card_image_of_maps_to (fun t ht => (hf t ht).1) 2
  intro q _
  let B := s.filter (fun t => f t = q)
  have close {t j : ℕ} (ht : t ∈ B) (hj : j ∈ B) : j ≤ t+1 := by
    obtain ⟨ht,et⟩ := mem_filter.mp ht; obtain ⟨hj,ej⟩ := mem_filter.mp hj
    have htn := mem_range.mp (hs ht); have hjn := mem_range.mp (hs hj)
    by_contra! hn
    have hx := P.order (a := t+1) (b := j) (by change t+1<n; omega) (by change j<n; omega) hn
    have h₁ := (hf t ht).2.2; rw [et] at h₁
    have h₂ := (hf j hj).2.1; rw [ej] at h₂
    exact (not_lt_of_ge (h₂.trans h₁)) hx
  calc B.card ≤ (range 2).card := card_le_card_of_injOn (fun t => t%2)
         (fun _ _ => mem_range.mpr (Nat.mod_lt _ (by decide))) (by
           intro t ht j hj eqv
           have hh := close ht hj; have hg := close hj ht
           change t%2=j%2 at eqv; omega)
       _ = 2 := card_range _
structure Rows where
  u : ℕ → List α
  nodup : ∀ t < n, (u t).Nodup
  mem_iff : ∀ t < n, ∀ i, i ∈ u t ↔ i ∈ P.active t
  order : ∀ t < n, ∀ i ∈ u t, ∀ j ∈ u t, (u t).idxOf i < (u t).idxOf j → P.h i (P.x t) ≤ P.h j (P.x t)
namespace Rows
variable {P}
theorem toFinset_eq (R : Rows P) {t : ℕ} (ht : t < n) : (R.u t).toFinset = P.active t := by
  ext i; exact List.mem_toFinset.trans (R.mem_iff t ht i)
private theorem contact (R : Rows P) {t : ℕ} (ht : t < n-1) {i j : α}
    (h : (i,j) ∈ inversionPairs (R.u t) (R.u (t+1))) : ∃ z ∈ Set.Icc (P.x t) (P.x (t+1)),
      z ∈ P.dom i ∧ z ∈ P.dom j ∧ P.h i z = P.h j z := by
  obtain ⟨hi,hi',hj,hj',h₁,h₂⟩ := mem_inversionPairs.mp h
  have ht' : t < n := by omega
  have ht1 : t+1 < n := by omega
  have hz := R.order t ht' i hi j hj h₁
  have hz' := R.order (t+1) ht1 j hj' i hi' h₂
  have live {s u} (hs : s < n) (hm : u ∈ R.u s) := P.mem_active.mp ((R.mem_iff s hs u).mp hm)
  have di := (P.ord i (live ht' hi).1).out (live ht' hi).2 (live ht1 hi').2
  have dj := (P.ord j (live ht' hj).1).out (live ht' hj).2 (live ht1 hj').2
  have hc := ((P.cont i (live ht' hi).1).mono di).sub ((P.cont j (live ht' hj).1).mono dj)
  obtain ⟨z,hzIJ,hv⟩ := intermediate_value_Icc (P.order.monotoneOn ht' ht1 (Nat.le_succ t)) hc
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨sub_nonpos.mpr hz, sub_nonneg.mpr hz'⟩)
  exact ⟨z,hzIJ,di hzIJ,dj hzIJ,sub_eq_zero.mp hv⟩
theorem count_swaps (R : Rows P) : ∑ t ∈ range (n-1), (inversionPairs (R.u t) (R.u (t+1))).card ≤
    2*k*P.ids.card^2 := by
  let F t := inversionPairs (R.u t) (R.u (t+1))
  refine (incidence_cap (range (n-1)) (P.ids ×ˢ P.ids) F (k:=2*k) ?_ ?_).trans_eq (by simp [sq])
  · intro t ht ⟨i,j⟩ h
    obtain ⟨hi,_,hj,_,_,_⟩ := mem_inversionPairs.mp h
    have htn := (mem_range.mp ht).trans_le (Nat.sub_le ..)
    exact mem_product.mpr ⟨(P.mem_active.mp ((R.mem_iff _ htn _).mp hi)).1, (P.mem_active.mp ((R.mem_iff _ htn _).mp hj)).1⟩
  · intro ⟨i,j⟩ hj
    by_cases hne : i = j
    · subst j; simp [F]
    obtain ⟨Q, hQ, h⟩ := P.ties i (mem_product.mp hj).1 j (mem_product.mp hj).2 hne
    refine (P.cover_intervals _ (filter_subset ..) Q ?_).trans (Nat.mul_le_mul_left 2 hQ)
    intro t ht
    obtain ⟨ht,hd⟩ := mem_filter.mp ht
    obtain ⟨z,hz,hi',hj',he⟩ := R.contact (mem_range.mp ht) hd
    exact ⟨z,h z hi' hj' he,hz⟩
def trace (R : Rows P) (cap : ℕ) (hcap : ∀ t<n, (P.active t).card ≤ cap) : Trace α n cap where
  row := R.u
  swaps := fun t => (inversionPairs (R.u t) (R.u (t+1))).card
  changes := fun t => (P.active t \ P.active (t+1)).card + (P.active (t+1) \ P.active t).card
  bounded t ht := by rw [← List.toFinset_card_of_nodup (R.nodup t ht), R.toFinset_eq ht]; exact hcap t ht
  step t ht := by
    simpa only [R.toFinset_eq ht, R.toFinset_eq (Nat.lt_of_succ_lt ht)] using
      Script.of_nodup (R.nodup t (Nat.lt_of_succ_lt ht)) (R.nodup (t+1) ht)
theorem trace_bounds (R : Rows P) {cap : ℕ} (hb : ∀ t<n, (P.active t).card ≤ cap) :
    (R.trace cap hb).S ≤ 2*k*P.ids.card^2 ∧ (R.trace cap hb).C ≤ 2*P.ids.card :=
  ⟨R.count_swaps, P.count_changes⟩
end Rows
end Sample
end Erdos104.RankSweep
