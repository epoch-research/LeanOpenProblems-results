import FormalConjecturesUtil

/-!
# Load-balanced representatives

Finite, disjoint candidate families with small maximum incidence admit a choice of
distinct representatives of the requested multiplicities, with uniformly bounded
incidence load. The condition on capacity is expressed purely in natural numbers.
-/

namespace Erdos184.CFS

open Finset

private theorem sum_load_le {E V : Type*} [Fintype V] (ends : E → Finset V)
    (S : Finset E) (h : ∀ e ∈ S, (ends e).card ≤ 2) :
    open scoped Classical in
    ∑ v, (S.filter (fun e ↦ v ∈ ends e)).card ≤ 2 * S.card := by
  classical
  calc
    _ = ∑ v, ∑ e ∈ S, (if v ∈ ends e then 1 else 0 : ℕ) := by simp [Finset.sum_boole]
    _ = ∑ e ∈ S, ∑ v, (if v ∈ ends e then 1 else 0 : ℕ) := Finset.sum_comm
    _ = ∑ e ∈ S, (ends e).card := by simp
    _ ≤ ∑ _e ∈ S, 2 := Finset.sum_le_sum h
    _ = _ := by simp [mul_comm]

/-- Given jobs of various types and a disjoint supply of candidate edges for each
type, assign distinct edges meeting a load limit `L`. More precisely this returns
a selected set with exactly the right size for each type. An edge is modelled by
its finite set of at most two endpoints in `V`. -/
theorem exists_placeholder_edges {I J E V : Type*} [Fintype V]
    (jobs : Finset I) (kind : I → J) (candidates : J → Finset E)
    (ends : E → Finset V) (Δ : J → ℕ) (L : ℕ)
    (hd : Pairwise fun j k ↦ Disjoint (candidates j) (candidates k))
    (he : ∀ j e, e ∈ candidates j → (ends e).card ≤ 2)
    (hL : 0 < L) :
    open scoped Classical in
    (∀ j v, ((candidates j).filter fun e ↦ v ∈ ends e).card ≤ Δ j) →
    (∀ i ∈ jobs,
      (jobs.filter (fun x ↦ kind x = kind i)).card +
        (2 * jobs.card / L) * Δ (kind i) ≤ (candidates (kind i)).card) →
    ∃ S : Finset E, S ⊆ jobs.biUnion (fun i ↦ candidates (kind i)) ∧
      S.card = jobs.card ∧
      (∀ j, (candidates j ∩ S).card = (jobs.filter (fun i ↦ kind i = j)).card) ∧
      ∀ v, (S.filter (fun e ↦ v ∈ ends e)).card ≤ L := by
  classical
  intro hdeg hroom
  suffices aux : ∀ P : Finset I, P ⊆ jobs → ∃ S : Finset E,
      S ⊆ P.biUnion (fun i ↦ candidates (kind i)) ∧ S.card = P.card ∧
      (∀ j, (candidates j ∩ S).card = (P.filter fun i ↦ kind i = j).card) ∧
      ∀ v, (S.filter (fun e ↦ v ∈ ends e)).card ≤ L by
    exact aux jobs (fun _ h ↦ h)
  intro P
  induction P using Finset.induction_on with
  | empty => intro _; exact ⟨∅, by simp⟩
  | insert i P hi ih =>
    intro hP
    have hP' : P ⊆ jobs := fun _ h ↦ hP (mem_insert_of_mem h)
    obtain ⟨S, hchoices, hcard, hcounts, hload⟩ := ih hP'
    let B : Finset V := univ.filter (fun v ↦ L ≤ (S.filter fun e ↦ v ∈ ends e).card)
    have hbudget : B.card ≤ 2 * jobs.card / L := by
      apply (Nat.le_div_iff_mul_le hL).mpr
      calc
        _ = ∑ _v ∈ B, L := by simp
        _ ≤ ∑ v ∈ B, (S.filter fun e ↦ v ∈ ends e).card :=
          sum_le_sum fun v hv ↦ (mem_filter.mp hv).2
        _ ≤ ∑ v, (S.filter fun e ↦ v ∈ ends e).card :=
          sum_le_sum_of_subset (subset_univ _)
        _ ≤ 2 * S.card := by
          apply sum_load_le
          intro e heS
          obtain ⟨x, _, hx⟩ := mem_biUnion.mp (hchoices heS)
          exact he _ _ hx
        _ ≤ _ := by rw [hcard]; gcongr
    let C := candidates (kind i)
    let K := B.biUnion (fun v ↦ C.filter fun e ↦ v ∈ ends e)
    have hK : K.card ≤ (2 * jobs.card / L) * Δ (kind i) := calc
      _ ≤ ∑ v ∈ B, (C.filter fun e ↦ v ∈ ends e).card := card_biUnion_le
      _ ≤ ∑ _v ∈ B, Δ (kind i) := sum_le_sum fun v _ ↦ hdeg (kind i) v
      _ = _ * Δ (kind i) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hbudget
    have hcnt : (C ∩ S).card < (jobs.filter fun x ↦ kind x = kind i).card := by
      rw [show C = candidates (kind i) from rfl, hcounts]
      have hp := card_le_card (filter_subset_filter (fun x ↦ kind x = kind i) hP)
      simpa [filter_insert, hi] using hp
    have hlt : ((C ∩ S) ∪ K).card < C.card := by
      have hu := card_union_le (C ∩ S) K
      have hr := hroom i (hP (mem_insert_self i P))
      change _ ≤ C.card at hr
      omega
    obtain ⟨e, heC, hefree⟩ : ∃ e ∈ C, e ∉ (C ∩ S) ∪ K := by
      by_contra! hn
      exact hlt.not_ge (card_le_card hn)
    have heS : e ∉ S := fun hs ↦ hefree (mem_union_left _ (mem_inter.mpr ⟨heC, hs⟩))
    have hfresh {v : V} (hv : v ∈ ends e) : v ∉ B := fun hb ↦
      hefree (mem_union_right _ (mem_biUnion.mpr ⟨v, hb, mem_filter.mpr ⟨heC,hv⟩⟩))
    refine ⟨insert e S, ?_, by simp [heS, hi, hcard], ?_, ?_⟩
    · intro f h
      rcases mem_insert.mp h with rfl | hs
      · exact mem_biUnion.mpr ⟨i, mem_insert_self _ _, heC⟩
      · obtain ⟨x, hx, hf⟩ := mem_biUnion.mp (hchoices hs)
        exact mem_biUnion.mpr ⟨x, mem_insert_of_mem hx, hf⟩
    · intro j
      by_cases hj : kind i = j
      · subst j
        simpa [insert_inter, filter_insert, show e ∈ candidates (kind i) from heC,
               heS, hi] using hcounts (kind i)
      · have hne : e ∉ candidates j := disjoint_left.mp (hd hj) heC
        simpa [insert_inter, filter_insert, hj, hne] using hcounts j
    · intro v
      by_cases hv : v ∈ ends e
      · have := hfresh hv
        have hlow : (S.filter (fun f ↦ v ∈ ends f)).card < L := by
          simpa [B] using this
        simpa [filter_insert, hv, heS] using hlow
      · simpa [filter_insert, hv] using hload v

/-- Representatives may be labelled by the individual jobs, rather than just
returned as a set. The load bound then counts the jobs using each vertex. -/
theorem exists_placeholder_embedding {I J E V : Type*} [Fintype V]
    (jobs : Finset I) (kind : I → J) (candidates : J → Finset E)
    (ends : E → Finset V) (Δ : J → ℕ) (L : ℕ)
    (hd : Pairwise fun j k ↦ Disjoint (candidates j) (candidates k))
    (he : ∀ j e, e ∈ candidates j → (ends e).card ≤ 2)
    (hL : 0 < L) :
    open scoped Classical in
    (∀ j v, ((candidates j).filter fun e ↦ v ∈ ends e).card ≤ Δ j) →
    (∀ i ∈ jobs,
      (jobs.filter (fun x ↦ kind x = kind i)).card +
        (2 * jobs.card / L) * Δ (kind i) ≤ (candidates (kind i)).card) →
    ∃ f : (↥jobs) ↪ E, (∀ i : jobs, f i ∈ candidates (kind i)) ∧
      ∀ v, (univ.filter fun i : jobs ↦ v ∈ ends (f i)).card ≤ L := by
  classical
  intro hdeg hroom
  obtain ⟨S, -, -, hcounts, hcap⟩ :=
    exists_placeholder_edges jobs kind candidates ends Δ L hd he hL hdeg hroom
  let B (j : J) := jobs.filter fun i ↦ kind i = j
  let T (j : J) := candidates j ∩ S
  let σ (j : J) : ↥(B j) ≃ ↥(T j) := Fintype.equivOfCardEq (by
    simpa only [Fintype.card_coe, B, T] using (hcounts j).symm)
  let xi (i : jobs) : B (kind i) := ⟨i.val, mem_filter.mpr ⟨i.property, rfl⟩⟩
  let f (i : jobs) : E := (σ (kind i) (xi i)).val
  have hf (i : jobs) : f i ∈ candidates (kind i) ∧ f i ∈ S :=
    mem_inter.mp ((σ (kind i) (xi i)).property)
  have finj : Function.Injective f := by
    intro i i' hh
    have hkind : kind i = kind i' := by
      by_contra hne
      exact disjoint_left.mp (hd hne) (hf i).1 (hh ▸ (hf i').1)
    apply Subtype.ext
    let b : B (kind i') := ⟨i.val, mem_filter.mpr ⟨i.property, hkind⟩⟩
    have aux (j : J) (hij : kind i = j) :
        (σ j ⟨i.val, mem_filter.mpr ⟨i.property, hij⟩⟩).val = f i := by
      subst j
      rfl
    have hb : (σ (kind i') b).val = f i := aux _ hkind
    exact congrArg (fun t : B (kind i') ↦ t.val)
      ((σ (kind i')).injective (Subtype.ext (hb.trans hh)))
  refine ⟨⟨f,finj⟩, (fun i ↦ (hf i).1), ?_⟩
  intro v
  let U : Finset jobs := univ.filter (fun i ↦ v ∈ ends (f i))
  have him : U.image f ⊆ S.filter (fun e ↦ v ∈ ends e) := by
    intro e h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact mem_filter.mpr ⟨(hf i).2, (mem_filter.mp hi).2⟩
  exact (card_image_of_injective U finj).symm.le.trans ((card_le_card him).trans (hcap v))

end Erdos184.CFS
