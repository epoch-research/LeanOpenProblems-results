import Submission.Sections
import Submission.Parity
import Submission.Overlap
/-! # Concentration bounds and exceptional lists -/
noncomputable section
namespace Erdos1083.Inc
open Module Finset
variable {I : Type} [Fintype I] {Q : Form I} {A B C T : Family I} {d a b k : ℕ} {L D ε : ℝ}
    {M N : P I}

open scoped Classical in
omit [Fintype I] in
lemma pop_le_size (A : Family I) (M : P I) : pop A M ≤ count A := cnt_mono (filter_subset ..)

lemma Reg.at_label (hA : Reg Q d a L A) (hs : Q.IsSymm) {j : ℕ} (hm : Label Q M j)
    (hk : 1 ≤ k) (h : j+k ≤ d) : pop A M * L^k ≤ L^a := by
  have hd := hA.low
  have hL := hA.Lpos
  by_cases hj : d-a < j
  · have hb := hA.cap (d-j) (by omega) (by omega) M (by rwa [show d-(d-j) = j by omega])
    exact (mul_le_mul_of_nonneg_right hb (pow_nonneg hL.le k)).trans (by
      rw [← pow_add]; exact pow_le_pow_right₀ hA.one (by omega))
  by_cases hl : (occupants A M).Nonempty
  · have hall (U : P I) (hu : U ∈ occupants A M) : U = M ∧ d-a = j := by
      obtain ⟨hu',hUM⟩ := mem_occupants.mp hu
      exact (label_sub hs (hA.labels _ hu') hm hUM).resolve_right hj
    have hcnt : pop A M ≤ 1 := by
      have H : occupants A M ⊆ {M} := fun _ hu => mem_singleton.mpr (hall _ hu).1
      simpa [count,pop] using cnt_mono H
    have := (hall _ hl.choose_spec).2
    exact (mul_le_of_le_one_left (pow_nonneg hL.le k) hcnt).trans
      (pow_le_pow_right₀ hA.one (by omega))
  rw [pop,not_nonempty_iff_eq_empty.mp hl]
  simpa [count] using pow_nonneg hL.le a

lemma Reg.shallow (hA : Reg Q d a L A) (hs : Q.IsSymm) (hk : 1 ≤ k)
    (hr : finrank ℝ M + k ≤ d+1 ∨ (finrank ℝ M + k ≤ d+2 ∧ ¬IsoPlane Q M)) :
    pop A M * L^k ≤ 2 * L^a := by
  obtain ⟨T,ht,he,hc⟩ := section_cover hs hr
  have sub : occupants A M ⊆ T.biUnion (occupants A) := by
    intro X hx
    obtain ⟨hx,h'⟩ := mem_occupants.mp hx
    obtain ⟨U,hu,hU⟩ := hc X _ (hA.labels X hx) h'
    exact mem_biUnion.mpr ⟨U,hu,mem_occupants.mpr ⟨hx,hU⟩⟩
  have hL := hA.Lpos
  calc
    _ ≤ (∑ U ∈ T, pop A U) * L^k := mul_le_mul_of_nonneg_right
      ((cnt_mono sub).trans (cnt_biUnion T (occupants A))) (by positivity)
    _ ≤ ∑ _U ∈ T, L^a := by
      rw [sum_mul]
      apply sum_le_sum
      intro U hu
      obtain ⟨j,hj,hl⟩ := he U hu
      exact hA.at_label hs hl hk hj
    _ ≤ _ := by
      rw [cnt_sum]
      exact mul_le_mul_of_nonneg_right (show (T.card : ℝ) ≤ 2 by exact_mod_cast ht) (by positivity)

lemma Reg.shallow_one (hA : Reg Q d a L A) (hs : Q.IsSymm)
    (hr : finrank ℝ M ≤ d ∨ (finrank ℝ M ≤ d+1 ∧ ¬IsoPlane Q M)) :
    pop A M ≤ 2 * L^(a-1) := by
  have hL := hA.Lpos
  apply le_of_mul_le_mul_right _ hL
  rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hA.pos]
  simpa using hA.shallow hs (k := 1) le_rfl (M := M) (by simpa using hr)

lemma Reg.partial (hA : Reg Q d a L A) (hs : Q.IsSymm) (hk : k < a)
    (hm : Label Q M (d-k)) (hn : ¬Perp Q M N) :
    pop A (M ⊓ ann Q N) ≤ 2 * L^(a-k-1) := by
  have hlt : M ⊓ ann Q N < M := lt_of_le_not_ge inf_le_left
    (fun he => hn (show M ≤ ann Q N from he.trans inf_le_right))
  have := hA.low
  have hr := partial_rank hs hm hlt
  have hL := hA.Lpos
  apply le_of_mul_le_mul_right _ (pow_pos hL (k+1))
  rw [mul_assoc,← pow_add,show a-k-1+(k+1)=a by omega]
  apply hA.shallow hs (Nat.le_add_left ..)
  rcases hr with h|⟨h,h'⟩
  · exact .inl (by omega)
  exact .inr ⟨by omega,h'⟩

lemma Reg.list (hA : Reg Q d a L A) (sp : Split Q d) :
    ∃ T : Family I, (∀ M, M ∈ T ↔ MaxIso Q d M ∧ Rich a L A M) ∧
      count T ≤ 4*L ∧ (∑ M ∈ T, pop A M) ≤ 20 * L^a :=
  rich_list hA (iso_color sp) (fun _ _ _ _ h => hA.shallow sp.sym (by decide) (.inl h))

/-- A bounded multiple of `L` maximal planes charges at most a bounded
multiple of the total size of the family. -/
lemma Reg.total (hA : Reg Q d a L A) (sp : Split Q d)
    (hM : ∀ M ∈ T, MaxIso Q d M) (ht : count T ≤ D*L) :
    (∑ M ∈ T, pop A M) ≤ (20+10*D) * L^a := by
  obtain ⟨R,hr,_,he⟩ := hA.list sp
  have h : ∀ M ∈ T, pop A M ≤ (if M ∈ R then pop A M else 0) + 10 * L^(a-1) := by
    intro M hm
    split
    · exact le_add_of_nonneg_right (by have := hA.Lpos; positivity)
    · rename_i hn
      rw [zero_add]
      exact le_of_not_gt (fun h => hn ((hr M).mpr ⟨hM M hm,h⟩))
  have hl := sum_le_sum h
  rw [sum_add_distrib, ← sum_filter,cnt_sum] at hl
  have h1 := (sum_le_sum_of_subset_of_nonneg (f := pop A)
    (show (T.filter fun M => M ∈ R) ⊆ R from fun _ hz => (mem_filter.mp hz).2)
    (fun i _ _ => pop0 _ _)).trans he
  have h2 : count T * (10 * L^(a-1)) ≤ (10 * D) * L^a := calc
    _ ≤ D*L * (10*L^(a-1)) := mul_le_mul_of_nonneg_right ht (by have := hA.Lpos; positivity)
    _ = (10*D) * (L^(a-1)*L) := by ring
    _ = _ := by rw [← pow_succ,Nat.sub_add_cancel hA.pos]
  rw [add_mul]
  exact hl.trans (add_le_add h1 h2)

/-- Edges covered by a short list of planes, but not excluded by the
rich-plane proviso at the parent scale. -/
lemma charge (sp : Split Q d) (hA : Reg Q d a L A) (hB : Reg Q d b L B)
    (hM : ∀ M ∈ T, MaxIso Q d M) (ht : count T ≤ D*L) :
    count (covered T (clean Q d a b L A B)) ≤ (20 * (20+10*D)) * L^(a+b-1) := by
  classical
  let s := clean Q d a b L A B
  let c := fun M => s.filter fun e => e.1 ≤ M ∧ e.2 ≤ M
  have hL := hA.Lpos
  have cut (M) (hm : M ∈ T) :
      count (c M) ≤ 10 * L^(a-1) * pop B M + 10 * L^(b-1) * pop A M := by
    have h₀ := pop0 B M; have h₁ := pop0 A M
    by_cases hn : (c M).Nonempty
    · have he : c M ⊆ occupants A M ×ˢ occupants B M := by
        intro e he
        obtain ⟨he,hl,hr⟩ := mem_filter.mp he
        obtain ⟨hx,hy,_⟩ := mem_clean.mp he
        exact mem_product.mpr ⟨mem_occupants.mpr ⟨hx,hl⟩,mem_occupants.mpr ⟨hy,hr⟩⟩
      have h := cnt_mono he
      rw [cnt_product] at h
      change count (c M) ≤ pop A M * pop B M at h
      obtain ⟨e,he⟩ := hn
      obtain ⟨he,hl,hr⟩ := mem_filter.mp he
      have hn := (mem_clean.mp he).2.2.2 M (hM M hm) hl hr
      by_cases r : Rich a L A M
      · rw [mul_comm (pop A M)] at h
        exact h.trans ((mul_le_mul_of_nonneg_right (le_of_not_gt (fun g => hn ⟨r,g⟩)) h₁).trans
          (le_add_of_nonneg_left (by positivity)))
      exact h.trans ((mul_le_mul_of_nonneg_right (le_of_not_gt r) h₀).trans
        (le_add_of_nonneg_right (by positivity)))
    rw [not_nonempty_iff_eq_empty.mp hn,show count (∅ : Edges I) = 0 by simp [count]]
    positivity
  have hc : covered T s ⊆ T.biUnion c := by
    intro e he
    obtain ⟨he,M,hm,h⟩ := mem_covered.mp he
    exact mem_biUnion.mpr ⟨M,hm,mem_filter.mpr ⟨he,h⟩⟩
  have h := ((cnt_mono hc).trans (cnt_biUnion T c)).trans (sum_le_sum cut)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at h
  have h' := h.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hB.total sp hM ht) (by positivity))
    (mul_le_mul_of_nonneg_left (hA.total sp hM ht) (by positivity)))
  refine h'.trans_eq ?_
  have := hA.pos; have := hB.pos
  have e1 : L^(a-1) * L^b = L^(a+b-1) := by rw [← pow_add, show a-1+b=a+b-1 by omega]
  have e2 : L^(b-1) * L^a = L^(a+b-1) := by rw [← pow_add, show b-1+a=a+b-1 by omega]
  linear_combination 10*(20+10*D)*e1 + 10*(20+10*D)*e2

end Erdos1083.Inc
