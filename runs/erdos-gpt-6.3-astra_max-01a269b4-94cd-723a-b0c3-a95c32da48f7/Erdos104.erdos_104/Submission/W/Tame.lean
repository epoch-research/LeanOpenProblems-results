import Submission.W.Growth

noncomputable section
namespace Erdos104.W
open Erdos104 D A M Finset

private lemma good_half (E : System) (F : ℕ → System)
    (h : ∀ i, ((F i).card:ℝ) ≤ (E.card:ℝ)/2 * ((1/(i+1:ℝ)) - 1/(↑(i+1:ℕ)+1:ℝ))) :
    ∃ G ⊆ E, (E.card:ℝ) ≤ 2*G.card ∧ ∀ e ∈ G, ∀ i, e ∉ F i := by
  classical
  let H := E.filter fun e => ∃ i, e ∈ F i
  have hs : H ⊆ E := filter_subset _ _
  choose! f hf using (show ∀ e ∈ H, ∃ i, e ∈ F i from fun e he => (mem_filter.mp he).2)
  let j := H.sup f + 1
  have hs' : H ⊆ (range j).biUnion F := by
    intro e he
    exact mem_biUnion.mpr ⟨f e,mem_range.mpr (Nat.lt_succ_of_le (le_sup he)),hf e he⟩
  have hb : (H.card:ℝ) ≤ E.card/2 := calc
    _ ≤ ∑ i ∈ range j, ((F i).card:ℝ) := by exact_mod_cast (card_le_card hs').trans card_biUnion_le
    _ ≤ ∑ i ∈ range j, (E.card:ℝ)/2 * ((1/(i+1:ℝ)) - 1/(↑(i+1:ℕ)+1:ℝ)) := sum_le_sum (fun i _ => h i)
    _ ≤ _ := by
      rw [← mul_sum, sum_range_sub' (fun i : ℕ => 1/(i+1:ℝ)), Nat.cast_zero, zero_add, div_one]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
  refine ⟨E \ H, sdiff_subset,?_,fun e he i h => (mem_sdiff.mp he).2
    (mem_filter.mpr ⟨(mem_sdiff.mp he).1,i,h⟩)⟩
  have ht : ((E\H).card:ℝ) + H.card = E.card := by exact_mod_cast card_sdiff_add_card_eq_card hs
  linarith

private lemma tame_factor {D B L : ℝ} (hd : 1 ≤ D) (hb : 1 ≤ B) (hl : 1 ≤ L)
    (ε : ℝ) (he : 0 < ε) : ∃ H : ℝ, 1 ≤ H ∧
    ∀ {n : Net D} {E : System}, Marks n E → (n.P.card:ℝ) ≤ B * E.card →
    ∀ k : ℝ, 0 < k → ∃ F : System, (F.card:ℝ) ≤ E.card*ε ∧ ∀ e ∉ F,
      ∀ r : ℝ, 0 < r → (hits n E e r ≤ 32*B*k^2 → hits n E e (L*r) ≤ H*k^2) ∧
      (k^2 ≤ hits n E e (L*r) → k^2 ≤ H * hits n E e r) ∨ e ∉ E := by
  classical
  obtain ⟨A,ha,h⟩ := growth hd hl
  let t := 32 * B
  have ht : 1 ≤ t := by unfold t; linarith
  let C := max (2*t) (2*A*t*B/ε)
  have htc : 2*t ≤ C := le_max_left _ _
  have hc : 1 ≤ C := by linarith
  have hc' : 2*A*t*B ≤ C*ε := (div_le_iff₀ he).mp (le_max_right _ _)
  refine ⟨C^2,one_le_pow₀ hc,?_⟩
  intro n E hn hP k hk
  let F := bad n E L (t*k) (C*k)
  let G := bad n E L (k/C) k
  have hp : 0 < C := by linarith
  have ht' : 2 * (t*k) ≤ C*k := by rw [← mul_assoc]; gcongr
  have hm : 2 * (k/C) ≤ k := by rw [← mul_div_assoc, div_le_iff₀ hp, mul_comm 2]; gcongr; linarith
  have hF : (F.card:ℝ) * (C*k) ≤ C*k*(E.card*ε/2) := calc
    _ ≤ A * (t*k) * n.P.card := h hn (by positivity) ht'
    _ ≤ A * (t*k) * (B*E.card) := by gcongr
    _ = (2*A*t*B)*(k*E.card/2) := by ring
    _ ≤ _ := by exact (mul_le_mul_of_nonneg_right hc' (show 0 ≤ k*E.card/2 by positivity)).trans_eq (by ring)
  have hG : (G.card:ℝ)*k*C ≤ C*k*(E.card*ε/2) := calc
    _ ≤ A * (k/C) * n.P.card * C := by exact mul_le_mul_of_nonneg_right (h hn (by positivity) hm) hp.le
    _ = A*k*n.P.card := by field_simp
    _ ≤ A*(t*k)*n.P.card := by gcongr; exact le_mul_of_one_le_left hk.le ht
    _ ≤ A*(t*k)*(B*E.card) := by gcongr
    _ = (2*A*t*B)*(k*E.card/2) := by ring
    _ ≤ _ := by exact (mul_le_mul_of_nonneg_right hc' (show 0 ≤ k*E.card/2 by positivity)).trans_eq (by ring)
  refine ⟨F ∪ G,?_,?_⟩
  · have hb' : ((F∪G).card:ℝ) ≤ F.card + G.card := by exact_mod_cast card_union_le F G
    refine hb'.trans (le_of_mul_le_mul_left ?_ (show 0 < C*k by positivity))
    linarith only [hF,hG]
  intro e hnF r hr
  by_cases hE : e ∈ E
  · left
    constructor
    · intro hs
      by_contra! hl'
      apply hnF
      apply mem_union.mpr; left; apply mem_filter.mpr
      refine ⟨hE,r,hr,hs.trans ?_,?_⟩
      · rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ ht (by decide : 2 ≠ 0)) (sq_nonneg k)
      · rw [mul_pow]; exact hl'.le
    · intro hl'
      by_contra! hs
      apply hnF
      apply mem_union.mpr; right; apply mem_filter.mpr
      refine ⟨hE,r,hr,?_,hl'⟩
      rw [div_pow, le_div_iff₀ (by positivity),mul_comm]; exact hs.le
  · right; exact hE
theorem tame {D B : ℝ} (hd : 1 ≤ D) (hb : 1 ≤ B) : ∃ H : ℕ → ℝ, (∀ j, 1 ≤ H j) ∧
    ∀ {n : Net D} {E : System}, Marks n E → (n.P.card:ℝ) ≤ B * E.card →
    ∀ k : ℝ, 0 < k → ∃ G ⊆ E, (E.card:ℝ) ≤ 2*G.card ∧
      ∀ e ∈ G, ∀ r : ℝ, 0 < r → ∀ j : ℕ, 1 ≤ j →
        (hits n E e (r/2) ≤ 32*B*k^2 → hits n E e (j*r) ≤ H j*k^2) ∧
        (k^2 ≤ hits n E e (2*r) → k^2 ≤ H j * hits n E e (r/j)) := by
  classical
  let g (i : ℕ) := 1 / (i+1:ℝ)
  have hg (i : ℕ) : 0 < (g i - g (i+1))/2 := by
    apply half_pos
    apply sub_pos.mpr
    unfold g
    exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  choose H hH hF using fun (i : ℕ) => tame_factor hd hb (L := 2 * (max (i:ℝ) 1))
    (by linarith only [le_max_right (i:ℝ) 1]) _ (hg i)
  refine ⟨H,hH,?_⟩
  intro n E hn hP k hk
  choose F hB hf using fun i => hF i hn hP k hk
  obtain ⟨G,hs,hg',h'⟩ := good_half E F (fun i => (hB i).trans_eq (by unfold g; ring))
  refine ⟨G,hs,hg',?_⟩
  intro e he r hr i hi
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h₁ := ((hf i e (h' e he i) _ (half_pos hr)).resolve_right (not_not.mpr (hs he))).1
  have h₂ := ((hf i e (h' e he i) (r/i) (by positivity)).resolve_right (not_not.mpr (hs he))).2
  rw [max_eq_left hi',show 2*i*(r/2) = (i:ℝ)*r by ring] at h₁
  rw [max_eq_left hi',show 2*i*(r/(i:ℝ)) = 2*r by field_simp] at h₂
  exact ⟨h₁,h₂⟩
end Erdos104.W
