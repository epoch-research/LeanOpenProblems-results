import Submission.A.Api

noncomputable section
namespace Erdos104.A
open Erdos104 D Cu

namespace ScaleAux

lemma chain {K L x y z : ℝ} (hk : 0 ≤ K) (hl : 0 ≤ L)
    (h : cmp K x y) (g : cmp L y z) : cmp (K * L) x z := by
  refine ⟨g.1, ?_, ?_⟩
  · rw [mul_assoc]
    exact h.2.1.trans (mul_le_mul_of_nonneg_left g.2.1 hk)
  · rw [mul_comm K L, mul_assoc]
    exact g.2.2.trans (mul_le_mul_of_nonneg_left h.2.2 hl)

def level (x : ℝ) := ⌊Real.log x⌋
def radius (K : ℝ) := ⌈Real.log K + 2⌉

lemma round_cmp {x : ℝ} (hx : 0 < x) : cmp (Real.exp 1) x (Real.exp (level x : ℝ)) := by
  refine ⟨Real.exp_pos _, ?_, ?_⟩
  · calc
      x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp ((level x : ℝ) + 1) := Real.exp_le_exp.mpr (Int.lt_floor_add_one _).le
      _ = _ := by rw [Real.exp_add, mul_comm]
  · calc
      Real.exp (level x : ℝ) ≤ Real.exp (Real.log x) := Real.exp_le_exp.mpr (Int.floor_le _)
      _ = x := Real.exp_log hx
      _ ≤ _ := le_mul_of_one_le_left hx.le (Real.one_le_exp zero_le_one)

/-- The integer defect of the product relation is in a fixed finite interval. -/
lemma defect {K u v w : ℝ} (hk : 0 < K) (hv : 0 < v) (hw : 0 < w)
    (h : cmp K u (v * w)) :
    -level u + level v + level w ∈ Set.Icc (-radius K) (radius K) := by
  have hu := pos_of_mul_pos_right (h.1.trans_le h.2.2) hk.le
  have hlo := Real.log_le_log hu h.2.1
  have hhi := Real.log_le_log h.1 h.2.2
  rw [Real.log_mul hk.ne' h.1.ne', Real.log_mul hv.ne' hw.ne'] at hlo
  rw [Real.log_mul hv.ne' hw.ne', Real.log_mul hk.ne' hu.ne'] at hhi
  have hB := Int.le_ceil (Real.log K + 2)
  unfold level radius
  rw [Set.mem_Icc]
  constructor <;> apply (Int.cast_le (R := ℝ)).mp <;> push_cast
  · linarith only [hB, hlo, Int.floor_le (Real.log u), Int.lt_floor_add_one (Real.log v),
      Int.lt_floor_add_one (Real.log w)]
  · linarith only [hB, hhi, Int.lt_floor_add_one (Real.log u), Int.floor_le (Real.log v),
      Int.floor_le (Real.log w)]

def ExactScale (J : ℝ) (d : Draw) (E : System) : Prop :=
  ∃ a b c : ℕ → ℝ, labels a b c E ∧ ∀ e ∈ E, cmp J (d.g e) (Real.exp (b (mid e)))

/-- Fixing the defect makes the logarithmic labels exactly additive. -/
lemma color {K : ℝ} (hk : 0 < K) {d : Draw} {E : System} (hne : E.Nonempty)
    {u v w : ℕ → ℝ} (h : ∀ e ∈ E, 0 < w (lst e) ∧ cmp K (d.g e) (v (mid e)) ∧
      cmp K (u (fst e)) (v (mid e) * w (lst e))) :
    ∃ q : Edge → Set.Icc (-radius K) (radius K),
      ∀ i F, F ⊆ E → F.Nonempty → (∀ e ∈ F, q e = i) → ExactScale (K * Real.exp 1) d F := by
  let r (e : Edge) := -level (u (fst e)) + level (v (mid e)) + level (w (lst e))
  have hr : ∀ e ∈ E, r e ∈ Set.Icc (-radius K) (radius K) := by
    intro e he
    obtain ⟨hw,hv,hu⟩ := h e he
    exact defect hk hv.1 hw hu
  obtain ⟨e₀,h₀⟩ := hne
  let q : Edge → Set.Icc (-radius K) (radius K) := fun e =>
    if he : e ∈ E then ⟨r e, hr e he⟩ else ⟨r e₀, hr e₀ h₀⟩
  refine ⟨q, ?_⟩
  intro i F hs _ hc
  refine ⟨fun j => -(level (u j) : ℝ), fun j => (level (v j) : ℝ),
    fun j => (i.val : ℝ) - (level (w j) : ℝ), ?_, ?_⟩
  · intro e he
    have hi : r e = i.val := by
      simpa only [q, dif_pos (hs he)] using congrArg Subtype.val (hc e he)
    simp only [← hi, r, Int.cast_add, Int.cast_neg, add_sub_cancel_right]
  · intro e he
    have hv := (h e (hs he)).2.1
    exact chain hk.le (Real.exp_pos _).le hv (round_cmp hv.1)

/-- Retain the drawing when extracting systems with a single label triple. -/
lemma band_of_labels {J : ℝ} (h : Dense (ExactScale J)) : Dense (Band J) := by
  have hm : hasMany (fun E => ∃ d, Good d E ∧ Band J d E) := by
    apply D.fiber_many
    obtain ⟨δ,hδ,H⟩ := h
    refine ⟨δ,hδ,fun L => ?_⟩
    obtain ⟨d,E,hg,⟨a,b,c,hlab,hcmp⟩,hn,hl⟩ := H L
    refine ⟨E,hg.slim,hg.real,⟨a,b,c,hlab,?_⟩,hn,hl⟩
    intro t _
    refine ⟨d,hg.sub (Finset.filter_subset _ _),Real.exp t.2.1,Real.exp_pos _,?_⟩
    intro e he
    obtain ⟨he,ht⟩ := Finset.mem_filter.mp he
    have hb : b (mid e) = t.2.1 := congrArg (fun s : Tag => s.2.1) ht
    rw [← hb]
    exact hcmp e he
  obtain ⟨δ,hδ,H⟩ := hm
  refine ⟨δ,hδ,fun L => ?_⟩
  obtain ⟨E,_,_,⟨d,hg,hb⟩,hn,hl⟩ := H L
  exact ⟨d,E,hg,hb,hn,hl⟩

end ScaleAux

open ScaleAux in
theorem scale {P : Draw → System → Prop} (h : Dense P) (K : ℝ) (hk : 1 ≤ K)
    (f : ∀ d E, Good d E → E.Nonempty → P d E → ∃ u v w : ℕ → ℝ, ∀ e ∈ E,
      0 < w (lst e) ∧ cmp K (d.g e) (v (mid e)) ∧
      cmp K (u (fst e)) (v (mid e) * w (lst e))) : Banded := by
  obtain ⟨_,h'⟩ := h.pass (R := fun _ : Set.Icc (-radius K) (radius K) =>
      ExactScale (K * Real.exp 1)) (by
    intro d E hg he hp
    obtain ⟨u,v,w,hf⟩ := f d E hg he hp
    exact color (zero_lt_one.trans_le hk) he hf)
  exact ⟨K * Real.exp 1, one_le_mul_of_one_le_of_one_le hk (Real.one_le_exp zero_le_one),
    band_of_labels h'⟩

theorem common {P : Draw → System → Prop} (h : Dense P) (K : ℝ) (hk : 1 ≤ K)
    (f : ∀ d E, Good d E → E.Nonempty → P d E → ∃ u v : ℕ → ℝ, ∀ e ∈ E,
       cmp K (d.g e) (u (fst e)) ∧ cmp K (d.g e) (v (mid e))) : Banded := by
  apply scale h (K * K) (one_le_mul_of_one_le_of_one_le hk hk)
  intro d E hg he hp
  obtain ⟨u,v,H⟩ := f d E hg he hp
  refine ⟨u,v,fun _ => 1,?_⟩
  intro e he'
  obtain ⟨hu,hv⟩ := H e he'
  have hk0 := zero_le_one.trans hk
  have hpos := pos_of_mul_pos_right (hv.1.trans_le hv.2.2) hk0
  have hgg := le_mul_of_one_le_left hpos.le hk
  have hgu : cmp K (u (fst e)) (d.g e) := ⟨hpos,hu.2.2,hu.2.1⟩
  refine ⟨zero_lt_one,ScaleAux.chain hk0 hk0 ⟨hpos,hgg,hgg⟩ hv,?_⟩
  rw [mul_one]
  exact ScaleAux.chain hk0 hk0 hgu hv

end Erdos104.A
