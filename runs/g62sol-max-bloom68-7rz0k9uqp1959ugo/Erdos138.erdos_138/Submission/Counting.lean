import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! A vertex-deletion counting local lemma for binary forbidden patterns. -/

namespace Erdos138Counting

open Finset
open scoped BigOperators

variable {α ι : Type*} [DecidableEq α]

/-- A coloring is encoded by its set of ones. The restriction to `s` only tests
constraints with support entirely in `s`. -/
noncomputable def solutions (E : Finset ι) (V : ι → Finset α)
    (B : ι → Finset (Finset α)) (s : Finset α) : Finset (Finset α) := by
  classical
  exact s.powerset.filter fun t => ∀ e ∈ E, V e ⊆ s → t ∩ V e ∉ B e

variable (E : Finset ι) (V : ι → Finset α) (B : ι → Finset (Finset α))

@[simp] theorem mem_solutions {s t : Finset α} :
    t ∈ solutions E V B s ↔ t ⊆ s ∧ ∀ e ∈ E, V e ⊆ s → t ∩ V e ∉ B e := by
  classical
  simp [solutions]

private theorem solutions_restrict {r s t : Finset α} (hrs : r ⊆ s)
    (ht : t ∈ solutions E V B s) : t ∩ r ∈ solutions E V B r := by
  refine (mem_solutions E V B).2 ⟨inter_subset_right, ?_⟩
  intro e he hV
  rw [inter_assoc, inter_eq_right.mpr hV]
  exact (mem_solutions E V B).1 ht |>.2 e he (hV.trans hrs)

/-- Constraints containing `v` whose whole support lies in `s`. -/
def incident (E : Finset ι) (V : ι → Finset α) (s : Finset α) (v : α) : Finset ι :=
  E.filter fun e => V e ⊆ s ∧ v ∈ V e

@[simp] theorem mem_incident {s : Finset α} {v : α} {e : ι} :
    e ∈ incident E V s v ↔ e ∈ E ∧ V e ⊆ s ∧ v ∈ V e := by
  simp [incident]

/-- Extending a coloring of `s.erase v` gives two candidates. A candidate failing at `e`
is recoverable from its parts on `s \\ V e` and `V e`. -/
theorem counting_step {s : Finset α} {v : α} (hv : v ∈ s) :
    2 * (solutions E V B (s.erase v)).card ≤ (solutions E V B s).card +
      ∑ e ∈ incident E V s v, (solutions E V B (s \ V e)).card * (B e).card := by
  classical
  let P := solutions E V B (s.erase v)
  let Q := P.image (insert v)
  let T := P ∪ Q
  let F (e : ι) := T.filter fun t => t ∩ V e ∈ B e
  have hP {t : Finset α} (ht : t ∈ P) : t ⊆ s.erase v :=
    ((mem_solutions E V B).1 ht).1
  have hPv {t : Finset α} (ht : t ∈ P) : v ∉ t :=
    fun h => notMem_erase v s (hP ht h)
  have hT {t : Finset α} (ht : t ∈ T) : t ⊆ s ∧ t.erase v ∈ P := by
    rcases mem_union.1 ht with ht | ht
    · exact ⟨(hP ht).trans (erase_subset _ _), by rwa [erase_eq_of_notMem (hPv ht)]⟩
    · obtain ⟨u, hu, rfl⟩ := mem_image.1 ht
      exact ⟨insert_subset hv ((hP hu).trans (erase_subset _ _)), by rwa [erase_insert (hPv hu)]⟩
  have hQT : Q.card = P.card := by
    apply card_image_of_injOn
    intro t ht u hu heq
    simpa only [erase_insert (hPv ht), erase_insert (hPv hu)] using congrArg (fun a => a.erase v) heq
  have hPQ : Disjoint P Q := by
    apply disjoint_left.2
    intro t ht htQ
    obtain ⟨u, _, rfl⟩ := mem_image.1 htQ
    exact hPv ht (mem_insert_self _ _)
  have hcT : T.card = 2 * P.card := by
    change (P ∪ Q).card = _
    rw [card_union_of_disjoint hPQ, hQT, two_mul]
  have hcover : T ⊆ solutions E V B s ∪ (incident E V s v).biUnion F := by
    intro t ht
    by_cases h : t ∈ solutions E V B s
    · exact mem_union_left _ h
    · refine mem_union_right _ (mem_biUnion.2 ?_)
      have hfail := (mem_solutions E V B (s := s) (t := t)).not.mp h
      simp only [(hT ht).1, true_and] at hfail
      push Not at hfail
      obtain ⟨e, he, hV, heB⟩ := hfail
      have hve : v ∈ V e := by
        by_contra hvne
        have hsub : V e ⊆ s.erase v := by
          intro x hx
          exact mem_erase.2 ⟨fun h => hvne (h ▸ hx), hV hx⟩
        have hrestr := ((mem_solutions E V B).1 (hT ht).2).2 e he hsub
        have heq : t.erase v ∩ V e = t ∩ V e := by
          ext x
          simp only [mem_inter, mem_erase]
          exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun h' => hvne (h' ▸ h.2), h.1⟩, h.2⟩⟩
        exact hrestr (heq.symm ▸ heB)
      exact ⟨e, (mem_incident E V).2 ⟨he, hV, hve⟩, mem_filter.2 ⟨ht, heB⟩⟩
  have hcardF (e : ι) (he : e ∈ incident E V s v) :
      (F e).card ≤ (solutions E V B (s \ V e)).card * (B e).card := by
    rw [← card_product]
    have hve := ((mem_incident E V).1 he).2.2
    have hr : s \ V e ⊆ s.erase v := by
      intro x hx
      obtain ⟨hxs, hxV⟩ := mem_sdiff.1 hx
      exact mem_erase.2 ⟨fun h => hxV (h.symm ▸ hve), hxs⟩
    apply card_le_card_of_injOn (fun t => (t ∩ (s \ V e), t ∩ V e))
    · intro t ht
      obtain ⟨ht, htB⟩ := mem_filter.1 ht
      refine mem_product.2 ⟨?_, htB⟩
      have hrestr := solutions_restrict E V B hr (hT ht).2
      have heq : t.erase v ∩ (s \ V e) = t ∩ (s \ V e) := by
        ext x
        simp only [mem_inter, mem_erase]
        exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨(mem_erase.1 (hr h.2)).1, h.1⟩, h.2⟩⟩
      rwa [heq] at hrestr
    · intro t ht u hu heq
      have htS := (hT (mem_filter.1 ht).1).1
      have huS := (hT (mem_filter.1 hu).1).1
      have h₁ := congrArg Prod.fst heq
      have h₂ := congrArg Prod.snd heq
      ext x
      by_cases hx : x ∈ V e
      · simpa only [mem_inter, hx, and_true] using Iff.of_eq (congrArg (fun a => x ∈ a) h₂)
      · have hd := Iff.of_eq (congrArg (fun a => x ∈ a) h₁)
        simp only [mem_inter, mem_sdiff, hx, not_false_eq_true, and_true] at hd
        exact ⟨fun ht => (hd.1 ⟨ht, htS ht⟩).1, fun hu => (hd.2 ⟨hu, huS hu⟩).1⟩
  rw [← hcT]
  calc
    T.card ≤ (solutions E V B s ∪ (incident E V s v).biUnion F).card := card_le_card hcover
    _ ≤ (solutions E V B s).card + ((incident E V s v).biUnion F).card := card_union_le _ _
    _ ≤ (solutions E V B s).card + ∑ e ∈ incident E V s v, (F e).card := by
      gcongr
      exact card_biUnion_le
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum hcardF) _

private theorem ratio_iterate (β : ℝ) (hβ : 0 ≤ β) {s : Finset α}
    (h : ∀ t ⊆ s, ∀ v ∈ t, β * ((solutions E V B (t.erase v)).card : ℝ) ≤
      (solutions E V B t).card) {r : Finset α} (hrs : r ⊆ s) :
    β ^ (s.card - r.card) * ((solutions E V B r).card : ℝ) ≤ (solutions E V B s).card := by
  induction s using Finset.strongInductionOn
  rename_i s ih
  by_cases heq : r = s
  · subst r
    simp
  · obtain ⟨v, hv, hvr⟩ := exists_of_ssubset (lt_of_le_of_ne hrs heq)
    have hsub : r ⊆ s.erase v := by
      intro x hx
      exact mem_erase.2 ⟨fun h => hvr (h ▸ hx), hrs hx⟩
    have hss : s.erase v ⊆ s := erase_subset _ _
    have hi := ih _ (erase_ssubset hv) (fun t ht => h t (ht.trans hss)) hsub
    have hcard : s.card - r.card = ((s.erase v).card - r.card) + 1 := by
      have := card_erase_of_mem hv
      have := card_le_card hsub
      have := card_pos.mpr ⟨v, hv⟩
      omega
    rw [hcard, pow_succ, mul_comm (β ^ _) β, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hi hβ).trans (h _ Subset.rfl _ hv)

/-- Weighted counting local lemma: each incident support of size `m` costs its number
of forbidden patterns divided by `β^(m-1)`. -/
theorem solution_of_weight {U : Finset α} {β : ℝ} (hβ : 0 < β)
    (hne : ∀ e ∈ E, (V e).Nonempty)
    (hweight : ∀ v ∈ U,
      ∑ e ∈ incident E V U v, ((B e).card : ℝ) / β ^ ((V e).card - 1) ≤ 2 - β) :
    (solutions E V B U).Nonempty := by
  have hratio : ∀ s ⊆ U, ∀ v ∈ s, β * ((solutions E V B (s.erase v)).card : ℝ) ≤
      (solutions E V B s).card := by
    intro s
    induction s using Finset.strongInductionOn
    rename_i s ih
    intro hs v hv
    let I := incident E V s v
    let n : ℝ := (solutions E V B (s.erase v)).card
    have hlocal : ∑ e ∈ I, ((B e).card : ℝ) / β ^ ((V e).card - 1) ≤ 2 - β := by
      apply le_trans _ (hweight v (hs hv))
      apply sum_le_sum_of_subset_of_nonneg
      · intro e he
        obtain ⟨heE, heV, hev⟩ := (mem_incident E V).1 he
        exact (mem_incident E V).2 ⟨heE, heV.trans hs, hev⟩
      · intro _ _ _
        positivity
    have hterm (e : ι) (he : e ∈ I) :
        ((solutions E V B (s \ V e)).card : ℝ) * (B e).card ≤
          ((B e).card : ℝ) / β ^ ((V e).card - 1) * n := by
      obtain ⟨_, heV, hev⟩ := (mem_incident E V).1 he
      have hsr : s \ V e ⊆ s.erase v := by
        intro x hx
        obtain ⟨hxs, hxV⟩ := mem_sdiff.1 hx
        exact mem_erase.2 ⟨fun h => hxV (h.symm ▸ hev), hxs⟩
      have hiter := ratio_iterate E V B β hβ.le
        (fun t ht => ih t (lt_of_le_of_lt ht (erase_ssubset hv))
          (ht.trans ((erase_subset _ _).trans hs))) hsr
      have hcard : (s.erase v).card - (s \ V e).card = (V e).card - 1 := by
        rw [card_erase_of_mem hv, card_sdiff_of_subset heV]
        have := card_le_card heV
        omega
      have hdiv : ((solutions E V B (s \ V e)).card : ℝ) ≤ n / β ^ ((V e).card - 1) := by
        apply (le_div_iff₀ (pow_pos hβ _)).2
        rw [mul_comm, ← hcard]
        exact hiter
      calc
        _ ≤ (n / β ^ ((V e).card - 1)) * (B e).card :=
          mul_le_mul_of_nonneg_right hdiv (Nat.cast_nonneg _)
        _ = _ := by ring
    have hsum : (∑ e ∈ I, ((solutions E V B (s \ V e)).card : ℝ) * (B e).card) ≤
        (2 - β) * n := by
      calc
        _ ≤ ∑ e ∈ I, ((B e).card : ℝ) / β ^ ((V e).card - 1) * n := sum_le_sum hterm
        _ = (∑ e ∈ I, ((B e).card : ℝ) / β ^ ((V e).card - 1)) * n := by rw [sum_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hlocal (Nat.cast_nonneg _)
    have hcount : 2 * n ≤ (solutions E V B s).card +
        ∑ e ∈ I, ((solutions E V B (s \ V e)).card : ℝ) * (B e).card := by
      dsimp only [n, I]
      exact_mod_cast counting_step E V B hv
    change β * n ≤ _
    linarith
  have hzero : solutions E V B (∅ : Finset α) = {∅} := by
    ext t
    simp only [mem_solutions, subset_empty, mem_singleton, and_iff_left_iff_imp]
    intro _ e he hVe
    exact False.elim ((hne e he).ne_empty hVe)
  have hiter := ratio_iterate E V B β hβ.le hratio (empty_subset U)
  rw [hzero, card_singleton, Nat.cast_one, mul_one] at hiter
  have hpos : 0 < ((solutions E V B U).card : ℝ) := (pow_pos hβ _).trans_le hiter
  exact card_pos.1 (by exact_mod_cast hpos)


end Erdos138Counting
