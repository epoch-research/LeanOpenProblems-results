import Submission.Graph.SampleBounds

/-!
# Simultaneous cut lower bounds and hereditary edge upper bounds

`reserve_of_parameters` is a finite sampler in the language of `Graph.Basic`.
Only the smaller side of a nontrivial cut is tested. The upper witnesses,
on the other hand, include *every* nonempty vertex subset.
-/

namespace CyclePartition.Sample

open Finset Real Filter

private theorem cross_swap (A B : Vertices) (E : Edges) : cross A B E = cross B A E := by
  have h (U V : Vertices) : cross U V E ⊆ cross V U E := by
    intro e he
    obtain ⟨he, x, hx, y, hy, rfl⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he, y, hy, x, hx, Sym2.eq_swap⟩
  exact Subset.antisymm (h A B) (h B A)

private theorem expands_small {Q : Vertices} {R : Edges} {s : ℝ}
    (h : ∀ U ⊆ Q, U.Nonempty → U.card ≤ (Q \ U).card →
      s * U.card ≤ ((cross U (Q \ U) R).card : ℝ)) : Expands Q R s := by
  have h' (U : Vertices) (hu : U ⊆ Q) (hk : U.card ≤ (Q \ U).card) :
      s * U.card ≤ ((cross U (Q \ U) R).card : ℝ) := by
    rcases U.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact h U hu hne hk
  intro U hu
  rcases le_total U.card (Q \ U).card with hsmall | hsmall
  · rw [min_eq_left (by exact_mod_cast hsmall)]
    exact h' U hu hsmall
  · rw [min_eq_right (by exact_mod_cast hsmall), cross_swap]
    have he := Finset.sdiff_sdiff_eq_self hu
    simpa only [he] using h' (Q \ U) sdiff_subset (by rwa [he])

private theorem cross_sub_ins {A Q : Vertices} (hA : A ⊆ Q) (E : Edges) :
    cross A (Q \ A) E ⊆ ins Q E := by
  classical
  intro e he
  obtain ⟨he, x, hx, y, hy, rfl⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he, by simpa [Sym2.mem_iff] using And.intro (hA hx) (mem_sdiff.mp hy).1⟩

private theorem ins_sub_ins {U Q : Vertices} (hU : U ⊆ Q) (E : Edges) : ins U E ⊆ ins Q E := by
  classical
  intro e he
  obtain ⟨he, h⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨he, fun x hx => hU (h x hx)⟩

private theorem card_ins_le_sq (U : Vertices) (E : Edges) : (ins U E).card ≤ U.card ^ 2 := by
  classical
  have h : ins U E ⊆ U.sym2 := fun _ he => mem_sym2_iff.mpr (mem_filter.mp he).2
  calc (ins U E).card ≤ U.sym2.card := card_le_card h
       _ ≤ _ := by rw [sym2_eq_image, pow_two, ← card_product]; exact card_image_le

private theorem filter_inter_of_subset {α : Type*} [DecidableEq α] {H R : Finset α}
    (h : R ⊆ H) (P : α → Prop) [DecidablePred P] : H.filter P ∩ R = R.filter P := by
  ext x
  simp only [mem_inter, mem_filter]
  exact ⟨fun hx => ⟨hx.2, hx.1.2⟩, fun hx => ⟨⟨h hx.1, hx.2⟩, hx.1⟩⟩

/-- Finite reserve lemma with explicit numerical conditions. `p` is the edge
retention probability, `s` the desired expansion, `cap k` the hereditary
upper bound, and `t > 0` the upper-tail tilt. `L` pays for enumerating subsets
of each size. No regularity, looplessness or bound on edges outside `Q` is
needed. -/
theorem reserve_of_parameters (Q : Vertices) (E : Edges) {d p s t L : ℝ}
    (he : Expands Q E d) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ht : 0 < t)
    (hbudget : Q.card * exp (-L) ≤ 1/4) (hs : s ≤ d*p/4) (hL : L ≤ d*p/4)
    (cap : ℕ → ℝ) (h0 : 0 ≤ cap 0)
    (hcap : ∀ k : ℕ, 1 ≤ k → k ≤ Q.card → (k : ℝ)^2 * p * exp t - t * cap k ≤ -L * k) :
    ∃ R ⊆ ins Q E, Expands Q R s ∧ ∀ U ⊆ Q, ((ins U R).card : ℝ) ≤ cap U.card := by
  classical
  let J := Q.powerset.erase ∅
  let I := J.filter fun U => U.card ≤ (Q \ U).card
  let A := fun U => cross U (Q \ U) E
  let B := fun U => ins U E
  have hJ {U} (h : U ∈ J) : U ⊆ Q := mem_powerset.mp (mem_erase.mp h).2
  have hIJ : I ⊆ J := filter_subset ..
  have hm {U} (h : U ∈ I) : d*p/4 * U.card ≤ (A U).card * p / 4 := by
    have hcut := he U (hJ (hIJ h))
    rw [min_eq_left (by exact_mod_cast (mem_filter.mp h).2)] at hcut
    calc d*p/4 * U.card = (d * U.card) * p / 4 := by ring
         _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcut hp0) (by norm_num)
  have hlow : ∑ U ∈ I, exp (-((A U).card * p) / 4) < 1/2 := by
    apply subset_budget Q hIJ hbudget
    intro U hU
    apply exp_le_exp.mpr
    linarith only [(mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg U.card)).trans (hm hU)]
  have hhigh : ∑ U ∈ J, exp ((B U).card * p * exp t - t * cap U.card) < 1/2 := by
    apply subset_budget Q (Subset.rfl : J ⊆ J) hbudget
    intro U hU
    have hk : 1 ≤ U.card := card_pos.mpr (nonempty_iff_ne_empty.mpr (mem_erase.mp hU).1)
    have hsq : ((B U).card : ℝ) ≤ (U.card : ℝ)^2 := by exact_mod_cast card_ins_le_sq U E
    apply exp_le_exp.mpr
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hp0)
      (exp_pos t).le) _).trans (hcap U.card hk (card_le_card (hJ hU)))
  obtain ⟨R, hR, hlo, hhi⟩ := exists_sandwich (ins Q E) I J A B
    (fun U hu => cross_sub_ins (hJ (hIJ hu)) E) (fun U hu => ins_sub_ins (hJ hu) E)
    hp0 hp1 ht (fun U => s * U.card) (fun U => cap U.card)
    (fun U hu => (mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg U.card)).trans (hm hu))
    (by linarith only [hlow, hhigh])
  have hrE : R ⊆ E := hR.trans (filter_subset ..)
  refine ⟨R, hR, expands_small ?_, ?_⟩
  · intro U hu hn hsml
    have hi : U ∈ I := mem_filter.mpr ⟨mem_erase.mpr ⟨hn.ne_empty, mem_powerset.mpr hu⟩, hsml⟩
    have heq : A U ∩ R = cross U (Q \ U) R := filter_inter_of_subset hrE _
    simpa only [heq] using hlo U hi
  · intro U hu
    rcases U.eq_empty_or_nonempty with rfl | hn
    · have hh := card_ins_le_sq ∅ R
      simp at hh
      simpa [hh] using h0
    · have hj : U ∈ J := mem_erase.mpr ⟨hn.ne_empty, mem_powerset.mpr hu⟩
      have heq : B U ∩ R = ins U R := filter_inter_of_subset hrE _
      simpa only [heq] using hhi U hj

end CyclePartition.Sample
