import Submission.Short184Chop
import Submission.Short184Incidence

/-! # Counting the unpaired residue of a maximal matching

Within one nonempty color/ordered-core type, fix a strand. Its at most
`L+1` vertices hit every strand left in that type. Summing the visit bound
over these vertices works with multiplicities and includes the fixed strand.
-/

namespace EG184.Routing.ShortPaths

variable {I V : Type*}

def Blocked (R : Multiset (Strand I V)) : Prop :=
  ∀ p ∈ R, ∀ q ∈ R, p.tag = q.tag → ¬ List.Disjoint p.word q.word

theorem visits_mono {A R : Multiset (Strand I V)} (h : R ≤ A) (v : V) :
    visits R v ≤ visits A v := by
  classical exact Multiset.countP_le_of_le _ h

/-- Count one visit per covered strand (more if it visits multiple witnesses). -/
private theorem cover_visits (S : Finset V) (A : Multiset (Strand I V))
    (hc : ∀ p ∈ A, ∃ v ∈ S, v ∈ p.word) : A.card ≤ ∑ v ∈ S, visits A v := by
  classical
  induction A using Multiset.induction with
  | empty => simp
  | cons p A ih =>
    obtain ⟨⟨v,hv,hm⟩,ht⟩ := Multiset.forall_mem_cons.mp hc
    have h₁ : 1 ≤ ∑ z ∈ S, if z ∈ p.word then 1 else 0 := calc
      1 = (if v ∈ p.word then 1 else 0) := (if_pos hm).symm
      _ ≤ _ := Finset.single_le_sum (f := fun z ↦ if z ∈ p.word then 1 else 0) (by simp) hv
    simpa only [Multiset.card_cons, visits_cons, Finset.sum_add_distrib] using Nat.add_le_add (ih ht) h₁

private theorem length_budget (A : Multiset (Strand I V)) (L : ℕ) (h : ∀ p ∈ A, p.raw.card ≤ L) :
    (raws A).card ≤ A.card * L := by
  induction A using Multiset.induction with
  | empty => simp [raws]
  | cons p A ih =>
    obtain ⟨hp,ht⟩ := Multiset.forall_mem_cons.mp h
    simpa only [raws, Multiset.cons_bind, Multiset.card_add, Multiset.card_cons, Nat.add_mul, one_mul,
      Nat.add_comm (A.card * L)] using Nat.add_le_add hp (ih ht)

/-- All left-over edges can be spent as singles at this cost. -/
theorem unmatched_edges [Fintype I] (R : Multiset (Strand I V)) (L d : ℕ) (hb : Blocked R)
    (hlen : ∀ p ∈ R, p.raw.card ≤ L) (hdeg : ∀ v, visits R v ≤ d) :
    (raws R).card ≤ (3 * (Fintype.card I)^2) * ((L+1)*d) * L := by
  classical
  have per_type (k : Col × I × I) : (R.map Strand.tag).count k ≤ (L+1)*d := by
    let A := R.filter (k = ·.tag)
    have sub : A ≤ R := Multiset.filter_le ..
    rw [Multiset.count_map]
    change A.card ≤ _
    by_cases hz : A = 0
    · simp [hz]
    obtain ⟨p,hp⟩ := Multiset.exists_mem_of_ne_zero hz
    obtain ⟨hpR, hpkey⟩ := Multiset.mem_filter.mp hp
    have cover : ∀ q ∈ A, ∃ v ∈ p.word.toFinset, v ∈ q.word := by
      intro q hq
      obtain ⟨hqR,hqkey⟩ := Multiset.mem_filter.mp hq
      by_contra! h
      exact hb p hpR q hqR (hpkey.symm.trans hqkey) (fun z hpz ↦ h z (List.mem_toFinset.mpr hpz))
    have size : p.word.length ≤ L+1 := by
      have hn := hlen p hpR
      rw [Strand.raw, edge_length] at hn; omega
    calc
      A.card ≤ ∑ v ∈ p.word.toFinset, visits A v := cover_visits _ _ cover
      _ ≤ ∑ _ ∈ p.word.toFinset, d := Finset.sum_le_sum fun v _ ↦ (visits_mono sub v).trans (hdeg v)
      _ = p.word.toFinset.card * d := by simp
      _ ≤ (L+1)*d := Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans size)
  have total : R.card ≤ (3 * (Fintype.card I)^2) * ((L+1)*d) := calc
    R.card = ∑ k : Col × I × I, (R.map Strand.tag).count k := by
      rw [Multiset.sum_count_eq_card (fun _ _ ↦ Finset.mem_univ _), Multiset.card_map]
    _ ≤ ∑ _ : Col × I × I, (L+1)*d := Finset.sum_le_sum fun k _ ↦ per_type k
    _ = _ := by simp [Col, pow_two]
  exact (length_budget R L hlen).trans (Nat.mul_le_mul_right L total)

end EG184.Routing.ShortPaths
