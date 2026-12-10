import Submission.Proof.SingleWeakMiddle

/-! Retained Gamma incidences have a canonical injective center vector.
All list coordinates are sampled independently from entire neighborhoods. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*} [Fintype V]
abbrev Lists (V : Type*) := V × Fin middleCount → V

noncomputable abbrev listFintype (V : Type*) [Fintype V] : Fintype (Lists V) :=
  @Pi.instFintype (V × Fin middleCount) (fun _ => V)
    (fun a b => Classical.propDecidable (a = b)) inferInstance (fun _ => inferInstance)
attribute [local instance 2000] listFintype

noncomputable def listLaw (K : SimpleGraph V) : FiniteLaw (Lists V) :=
  FiniteLaw.independent (fun j : V × Fin middleCount => neighborLaw K j.1)

def firstMiddle (B : Lists V) (p : V) : V := B (p,0)

noncomputable def canonicalCenter (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4)
    (p A z : V) : V :=
  if h : (centers G K C H role (fun _ => z) p A).Nonempty then h.choose else p

lemma canonical_mem (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p A z : V)
    (hz : z ∈ possibleMiddles G K C H role p A) :
    canonicalCenter G K C H role p A z ∈ centers G K C H role (fun _ => z) p A := by
  have h := (mem_filter.1 hz).2
  simp only [canonicalCenter,dif_pos h]
  exact h.choose_spec

def RawIncidence (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V) (p A : V) : Prop :=
  ∀ i, B (p,i) ∈ possibleMiddles G K C H role p A

def GoodIncidence (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V) (p A : V) : Prop :=
  RawIncidence G K C H role B p A ∧
  Function.Injective (fun i => canonicalCenter G K C H role p A (B (p,i)))

lemma good_center_mem (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V)
    {p A : V} (h : GoodIncidence G K C H role B p A) (i : Fin middleCount) :
    canonicalCenter G K C H role p A (B (p,i)) ∈ centers G K C H role (fun p => B (p,i)) p A :=
  canonical_mem G K C H role p A _ (h.1 i)

lemma raw_roles (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V)
    {p A : V} (h : RawIncidence G K C H role B p A) : role p = 0 ∧ role A = 2 ∧ K.Adj p A := by
  have hc := (mem_centers G K C H role (fun p => B (p,0)) _ _ _).1
    (canonical_mem G K C H role p A _ (h 0))
  exact ⟨hc.2.1,hc.2.2.2.1,hc.1.2.2.1⟩

noncomputable def listGamma (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V) : SimpleGraph V where
  Adj p A := GoodIncidence G K C H role B p A ∨ GoodIncidence G K C H role B A p
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro p h
    rcases h with h | h <;> have hr := raw_roles G K C H role B h.1 <;> omega⟩

lemma listGamma_at_P (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V)
    {p A : V} (hp : role p = 0) : (listGamma G K C H role B).Adj p A ↔ GoodIncidence G K C H role B p A := by
  constructor
  · rintro (h | h)
    · exact h
    · have hr := raw_roles G K C H role B h.1; omega
  · exact Or.inl

lemma listGamma_le_gamma (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V) :
    listGamma G K C H role B ≤ gamma G K C H role (firstMiddle B) := by
  intro x y h
  rcases h with h | h
  · exact Or.inl ⟨_,good_center_mem G K C H role B h 0⟩
  · exact Or.inr ⟨_,good_center_mem G K C H role B h 0⟩

lemma listGamma_le (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V) :
    listGamma G K C H role B ≤ K :=
  (listGamma_le_gamma G K C H role B).trans (gamma_le G K C H role (firstMiddle B))

lemma listGamma_bipartite (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V) :
    (listGamma G K C H role B).IsBipartiteWith {v | role v = 0} {v | role v = 2} :=
  bipartite_mono _ _ (listGamma_le_gamma G K C H role B) _ _ (gamma_bipartite G K C H role (firstMiddle B))

lemma listGamma_same_middle_cap (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ)
    (role : V → Fin 4) (B : Lists V) (A z : V) (hA : role A = 2) :
    (((listGamma G K C H role B).neighborFinset A).filter fun p => firstMiddle B p = z).card ≤ C := by
  have hs : (listGamma G K C H role B).neighborFinset A ⊆
      (gamma G K C H role (firstMiddle B)).neighborFinset A := by
    intro p hp
    simpa only [SimpleGraph.mem_neighborFinset] using
      listGamma_le_gamma G K C H role B (by simpa only [SimpleGraph.mem_neighborFinset] using hp)
  exact (card_le_card (filter_subset_filter _ hs)).trans
    (gamma_same_middle_cap G K hKG C H role (firstMiddle B) A z hA)

lemma good_middle_injective (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V)
    {p A : V} (h : GoodIncidence G K C H role B p A) : Function.Injective (fun i => B (p,i)) := by
  intro i j he
  apply h.2
  exact congrArg (canonicalCenter G K C H role p A) he

noncomputable def incidenceProbability (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p A : V) : ℝ :=
  ((possibleMiddles G K C H role p A).card : ℝ) / K.degree p

lemma neighbor_possible_probability (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p A : V) :
    (neighborLaw K p).prob (fun z => z ∈ possibleMiddles G K C H role p A) =
      incidenceProbability G K C H role p A := by
  have he := gamma_incidence_prob G K C H role p A
  simp only [centers_ne_iff_middle,middleLaw,FiniteLaw.independent_one] at he
  exact he

lemma raw_probability (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (p A : V) :
    (listLaw K).prob (fun B => RawIncidence G K C H role B p A) =
      incidenceProbability G K C H role p A ^ middleCount := by
  have hinj : Function.Injective (fun i : Fin middleCount => (p,i)) := by
    intro i j h; exact congrArg Prod.snd h
  rw [listLaw]
  change (FiniteLaw.independent (fun j : V × Fin middleCount => neighborLaw K j.1)).prob
    (fun B => ∀ i : Fin middleCount, B (p,i) ∈ possibleMiddles G K C H role p A) = _
  rw [FiniteLaw.independent_injection _ _ hinj]
  simp only [neighbor_possible_probability,prod_const,card_univ,Fintype.card_fin]

lemma listGamma_edges_sum (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : Lists V) :
    (listGamma G K C H role B).edgeFinset.card =
      ∑ p : V, ∑ A : V, if GoodIncidence G K C H role B p A then 1 else 0 := by
  let Γ := listGamma G K C H role B
  let P := univ.filter fun v => role v = 0
  let Q := univ.filter fun v => role v = 2
  have hPQ : Γ.IsBipartiteWith (P : Set V) Q := by simpa [P,Q] using listGamma_bipartite G K C H role B
  have hc (A : V) : (if role A = 2 then Γ.degree A else 0) =
      ∑ p : V, if GoodIncidence G K C H role B p A then 1 else 0 := by
    by_cases hA : role A = 2
    · have hn : Γ.neighborFinset A = univ.filter fun p => GoodIncidence G K C H role B p A := by
        ext p
        simp only [SimpleGraph.mem_neighborFinset,mem_filter,mem_univ,true_and]
        change (GoodIncidence G K C H role B A p ∨ GoodIncidence G K C H role B p A) ↔ _
        constructor
        · rintro (h | h)
          · have hr := raw_roles G K C H role B h.1; omega
          · exact h
        · exact Or.inr
      rw [if_pos hA,← Γ.card_neighborFinset_eq_degree,hn,card_eq_sum_ones,sum_filter]
    · have hn (p : V) : ¬ GoodIncidence G K C H role B p A := by
        intro h; exact hA (raw_roles G K C H role B h.1).2.1
      simp [hA,hn]
  calc
    _ = ∑ A ∈ Q, Γ.degree A := (Γ.isBipartiteWith_sum_degrees_eq_card_edges' hPQ).symm
    _ = ∑ A : V, if role A = 2 then Γ.degree A else 0 := by simp only [Q,sum_filter]
    _ = ∑ A : V, ∑ p : V, if GoodIncidence G K C H role B p A then 1 else 0 := sum_congr rfl (fun A _ => hc A)
    _ = _ := sum_comm

lemma listGamma_expected_edges (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) :
    (listLaw K).expect (fun B => ((listGamma G K C H role B).edgeFinset.card : ℝ)) =
      ∑ p : V, ∑ A : V, (listLaw K).prob (fun B => GoodIncidence G K C H role B p A) := by
  have he (B : Lists V) : ((listGamma G K C H role B).edgeFinset.card : ℝ) =
      ∑ p : V, ∑ A : V, if GoodIncidence G K C H role B p A then (1 : ℝ) else 0 := by
    exact_mod_cast listGamma_edges_sum G K C H role B
  simp_rw [he,FiniteLaw.expect_sum]
  rfl

end SingleWeak
