import Submission.EG.SpacingCut
import Submission.EG.SpacingLoads

/-! # Vertex budgets for the graph

Use a maximum cut as the fixed two-coloring. Within each color class freeze the
anchor and comparison marks, and resample the pivots. Finally sum over ordered
incidences: the inverse-degree charge is paid at most once per pivot vertex.
-/
namespace EG184.Spacing
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {V : Type*} [Fintype V] {K : ℕ}

def pivots (G : SimpleGraph V) (c : V → Bool) (v : V) (b : Bool) :=
  (G.neighborFinset v).filter fun u => c u = b

def cmp (G : SimpleGraph V) (c : V → Bool) (v u : V) := (opposite G c u).erase v

def marks (G : SimpleGraph V) (c : V → Bool) (x : V → Slot K) (v u : V) :=
  mark x (x v) (cmp G c v u)

def part (G : SimpleGraph V) (c : V → Bool) (x : V → Slot K) (v : V) (b : Bool) :=
  allowance x (x v) (pivots G c v b) (marks G c x v)

def budget (G : SimpleGraph V) (c : V → Bool) (x : V → Slot K) (v : V) := ∑ b : Bool, part G c x v b

lemma budget_nn (G : SimpleGraph V) (c : V → Bool) (x : V → Slot K) (v : V) : 0 ≤ budget G c x v :=
  sum_nonneg fun _ _ => allowance_nn _ _ _ _ fun _ _ => mark_nn ..

lemma sum_pivots (G : SimpleGraph V) (c : V → Bool) (v : V) (f : V → ℝ) :
    (∑ b : Bool, ∑ u ∈ pivots G c v b, f u) = ∑ u ∈ G.neighborFinset v, f u := by
  simp only [pivots,sum_filter]; rw [sum_comm]; simp

lemma avg_part (G : SimpleGraph V) (c : V → Bool) (v : V) (b : Bool) :
    avg (fun x : V → Slot K => part G c x v b) ≤
    avg (fun x : V → Slot K => 1 + 10 * weight K (pivots G c v b) (marks G c x v)) := by
  let P := pivots G c v b
  have hv : v ∉ P := fun h => G.notMem_neighborFinset_self v (mem_filter.mp h).1
  have hc {u} (hu : u ∈ P) {j} (hj : j ∈ cmp G c v u) : j ∉ P := by
    intro hmem
    have h₁ : c j ≠ c u := (mem_filter.mp (mem_erase.mp hj).2).2
    exact h₁ ((mem_filter.mp hmem).2.trans (mem_filter.mp hu).2.symm)
  rw [avg_mix P (fun x : V → Slot K => part G c x v b)]
  apply avg_mono; intro x
  have he (y : V → Slot K) : part G c (mix P x y) v b = allowance y (x v) P (marks G c x v) := by
    have ha : mix P x y v = x v := by simp [mix,hv]
    unfold part; rw [ha]; apply allowance_congr _ P (fun i hi => by simp [mix,hi])
    intro u hu; unfold marks; rw [ha]; apply mark_congr; intro j hj; simp [mix,hc hu hj]
  rw [avg_congr he]; exact avg_allowance _ P _ (fun _ _ => mark_nn ..)

private lemma radius_le_size (x : V → ℕ) (l : ℕ) (v : V) (S : Finset V) (b : Bool) :
    radius x l v S b ≤ 2^l := (card_filter_le ..).trans_eq (card_range _)

lemma bill_le_budget (G : SimpleGraph V) (c : V → Bool) (x : V → Slot K) (v : V)
    {l : ℕ} (hl : l < K) : bill G (pos x) l v ≤ budget G c x v := by
  calc
    _ ≤ ∑ b : Bool, load x (x v) (pivots G c v b) (marks G c x v) l := by
      unfold load; rw [sum_pivots, G.neighborFinset_eq_filter, sum_filter]; unfold bill
      apply sum_le_sum; intro u _
      by_cases h : G.Adj u v ∧ Across (pos x) l u v
      · rw [if_pos h,if_pos h.1.symm,hit_one _ h.2,mul_one]
        let D := (G.neighborFinset u).erase v
        have hsub : cmp G c v u ⊆ D := by
          intro w hw; obtain ⟨hne,hw'⟩ := mem_erase.mp hw
          exact mem_erase.mpr ⟨hne,(mem_filter.mp hw').1⟩
        apply le_min
        · apply (div_le_one (by positivity)).mpr
          exact_mod_cast max_le (radius_le_size (pos x) l v D false) (radius_le_size (pos x) l v D true)
        · apply div_le_div_of_nonneg_right _ (by positivity)
          exact max_le (radius_le_mark x v hsub hl false) (radius_le_mark x v hsub hl true)
      · rw [if_neg h]; split
        · exact mul_nonneg (cap_nn _ (mark_nn ..)) (hit_nn ..)
        · rfl
    _ ≤ _ := by unfold budget part; exact sum_le_sum fun b _ => load_le_allowance x _ _ _ hl

private lemma avg_unit (G : SimpleGraph V) (c : V → Bool)
    (hc : ∀ u, (G.neighborFinset u).card ≤ 2*(opposite G c u).card) (v u : V) (hu : u ∈ G.neighborFinset v) :
    avg (fun x : V → Slot K => marks G c x v u / (2:ℝ)^K) ≤ 384 / (G.neighborFinset u).card := by
  let C := cmp G c v u
  have h₁ := avg_mark (K := K) C (v := v) (by simp [C,cmp])
  have h₂ := pred_card_le_card_erase (s := opposite G c u) (a := v)
  have hdpos : 0 < (G.neighborFinset u).card := card_pos.mpr ⟨v, (G.mem_neighborFinset ..).mpr
    ((G.mem_neighborFinset ..).mp hu).symm⟩
  have hd : ((G.neighborFinset u).card : ℝ) ≤ 2*((C.card:ℝ)+1) := by
    have ha : (opposite G c u).card ≤ C.card+1 := by change _ ≤ ((opposite G c u).erase v).card+1; omega
    exact_mod_cast (hc u).trans (Nat.mul_le_mul_left 2 ha)
  simp only [div_eq_mul_inv,avg_mul_const]
  calc
    _ ≤ (192*(2:ℝ)^K / (C.card+1 : ℝ)) * ((2:ℝ)^K)⁻¹ := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = 192/(C.card+1 : ℝ) := by field_simp
    _ ≤ _ := by
      rw [← div_eq_mul_inv]; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr; linarith

lemma avg_total_budget (G : SimpleGraph V) (c : V → Bool)
    (hc : ∀ u, (G.neighborFinset u).card ≤ 2*(opposite G c u).card) :
    avg (fun x : V → Slot K => ∑ v, budget G c x v) ≤ 3842 * Fintype.card V := by
  have hpart (v : V) (b : Bool) : avg (fun x : V → Slot K => part G c x v b) ≤
      1+10*∑ u ∈ pivots G c v b, (384:ℝ)/(G.neighborFinset u).card := by
    apply (avg_part G c v b).trans
    simp only [avg_add,avg_const,avg_scale,weight,avg_sum]
    gcongr with u hu
    exact avg_unit G c hc v u (mem_filter.mp hu).1
  have hbudget (v : V) : avg (fun x : V → Slot K => budget G c x v) ≤
      2+10*∑ u ∈ G.neighborFinset v, (384:ℝ)/(G.neighborFinset u).card := by
    simp only [budget,avg_sum]; apply (sum_le_sum (fun b _ => hpart v b)).trans
    rw [sum_add_distrib, ← mul_sum,sum_pivots]; simp
  let q (u : V) : ℝ := (384:ℝ)/(G.neighborFinset u).card
  have hrev : (∑ v : V, ∑ u ∈ G.neighborFinset v, q u) = ∑ u : V, ∑ v ∈ G.neighborFinset u, q u := by
    simp only [G.neighborFinset_eq_filter,sum_filter]; rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [G.adj_comm v u]
  have hsum : (∑ v : V, ∑ u ∈ G.neighborFinset v, q u) ≤ ∑ _ : V, (384:ℝ) := by
    rw [hrev]; apply sum_le_sum; intro u _; simp only [sum_const,nsmul_eq_mul,q]
    by_cases h : (G.neighborFinset u).card = 0
    · simp [h]
    · have hh : ((G.neighborFinset u).card : ℝ) ≠ 0 := by exact_mod_cast h
      apply le_of_eq; field_simp
  rw [avg_sum]; apply (sum_le_sum (fun v _ => hbudget v)).trans
  rw [sum_add_distrib,← mul_sum]; simp only [sum_const,card_univ,nsmul_eq_mul] at hsum ⊢
  dsimp only [q] at hsum; linarith

end
end EG184.Spacing
