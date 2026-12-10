import Submission.ProductBernoulli

/-! Deterministic matching approximation after deleting disjoint wedges; probability
estimates from the vertex cylinder upper bound under sparse independent selection. -/

namespace Erdos66.SparseGraph

open Finset
open scoped BigOperators

universe u v w
variable {V : Type u} [DecidableEq V] {ι : Type v} [DecidableEq ι]

/-- A `wedge` is an ordered pair of distinct intersecting supports. -/
def Wedges (E : Finset ι) (vars : ι → Finset V) : Finset (ι × ι) :=
  (E ×ˢ E).filter fun z ↦ z.1 ≠ z.2 ∧ ¬Disjoint (vars z.1) (vars z.2)

def WVars (vars : ι → Finset V) (z : ι × ι) : Finset V := vars z.1 ∪ vars z.2

/-- If a finite support hypergraph has degree at most `T` and arity at most `b`,
it has either `k` vertex-disjoint wedges or a matching omitting at most `2*b*k*T`
edges. -/
theorem matching_or_wedges (E : Finset ι) (vars : ι → Finset V) (T k b : ℕ)
    (hdeg : ∀ v, (E.filter (fun e => v ∈ vars e)).card ≤ T)
    (hvars : ∀ e ∈ E, (vars e).card ≤ b) :
    (∃ M ⊆ E, (M : Set ι).PairwiseDisjoint vars ∧ (E \ M).card ≤ 2 * b * k * T) ∨
    (∃ F ⊆ Wedges E vars, (F : Set (ι × ι)).PairwiseDisjoint (WVars vars) ∧ k ≤ F.card) := by
  classical
  let P := (Wedges E vars).powerset.filter fun (F : Finset (ι × ι)) => (F : Set (ι × ι)).PairwiseDisjoint (WVars vars)
  have hn : P.Nonempty := ⟨∅, by simp [P]⟩
  obtain ⟨F,hF,hmax⟩ := Finset.exists_max_image P Finset.card hn
  obtain ⟨hss,hd⟩ := Finset.mem_filter.mp (show F ∈ (Wedges E vars).powerset.filter _ from hF)
  have hFE := Finset.mem_powerset.mp hss
  by_cases hk : k ≤ F.card
  · exact Or.inr ⟨F,hFE,hd,hk⟩
  · left
    let D := F.biUnion (WVars vars)
    have hD (z) (hz : z ∈ F) : WVars vars z ⊆ D := subset_biUnion_of_mem _ hz
    let M := E.filter fun e => Disjoint (vars e) D
    refine ⟨M, filter_subset _ _, ?_, ?_⟩
    · intro e he f hf hef
      by_contra hc
      obtain ⟨hE,heD⟩ := mem_filter.mp (show e ∈ E.filter _ from he)
      obtain ⟨hF',hfD⟩ := mem_filter.mp (show f ∈ E.filter _ from hf)
      have hw : (e,f) ∈ Wedges E vars := mem_filter.mpr ⟨mem_product.mpr ⟨hE,hF'⟩, hef,hc⟩
      have huD : Disjoint (WVars vars (e,f)) D := Finset.disjoint_union_left.mpr ⟨heD,hfD⟩
      have hnew : (e,f) ∉ F := by
        intro hcontra
        have hu := huD.mono_right (hD (e,f) hcontra)
        have hz : WVars vars (e,f) = ∅ := by simpa using hu
        have hze : vars e = ∅ := Finset.union_eq_empty.mp hz |>.1
        apply hc; change Disjoint (vars e) (vars f); simp [hze]
      have hmem : insert (e,f) F ∈ P := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_powerset.mpr (insert_subset hw hFE), ?_⟩
        rw [coe_insert]
        apply hd.insert
        intro z hz _
        exact huD.mono_right (hD z hz)
      have hbig := hmax _ hmem
      rw [card_insert_of_notMem hnew] at hbig
      omega
    · have hcD : D.card ≤ 2*b*k := calc
        _ ≤ ∑ z ∈ F, (WVars vars z).card := Finset.card_biUnion_le
        _ ≤ ∑ _z ∈ F, 2*b := by
          apply Finset.sum_le_sum
          intro z hz
          obtain ⟨hprod,_⟩ := Finset.mem_filter.mp (show z ∈ (E ×ˢ E).filter _ from hFE hz)
          obtain ⟨h1,h2⟩ := Finset.mem_product.mp hprod
          exact (Finset.card_union_le _ _).trans (by have := hvars z.1 h1; have := hvars z.2 h2; omega)
        _ ≤ _ := by simp; nlinarith [Nat.le_of_lt (lt_of_not_ge hk)]
      have hcov : E \ M ⊆ D.biUnion (fun v => E.filter (fun e => v ∈ vars e)) := by
        intro e he
        obtain ⟨heE,hnM⟩ := mem_sdiff.mp he
        have hnD : ¬Disjoint (vars e) D := fun h => hnM (mem_filter.mpr ⟨heE,h⟩)
        obtain ⟨v,hve,hvD⟩ := Finset.not_disjoint_iff.mp hnD
        exact mem_biUnion.mpr ⟨v,hvD,mem_filter.mpr ⟨heE,hve⟩⟩
      calc
        _ ≤ _ := Finset.card_le_card hcov
        _ ≤ _ := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ D, T := Finset.sum_le_sum (fun v _ => hdeg v)
        _ ≤ _ := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right T hcD

/-- Bare finite-event probability API. `cylinder` is all that is used of
independence. This works in particular for a product of finitely many Bernoulli
variables; measurability questions do not enter the combinatorial bounds. -/
structure SelLaw (V : Type u) [DecidableEq V] (Ω : Type w) where
  outcome : Ω → Finset V
  prob : Set Ω → ℝ
  weight : V → ℝ
  weight_nonneg : ∀ v, 0 ≤ weight v
  empty : prob ∅ = 0
  mono : Monotone prob
  union : ∀ A B, prob (A ∪ B) ≤ prob A + prob B
  cylinder : ∀ s, prob {ω | s ⊆ outcome ω} ≤ ∏ v ∈ s, weight v

namespace SelLaw
variable {Ω : Type w} (P : SelLaw V Ω)

lemma biUnion_le {I : Type*} (s : Finset I) (f : I → Set Ω) :
    P.prob (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, P.prob (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [P.empty]
  | insert i s hi ih =>
    simpa [hi] using (P.union (f i) (⋃ j ∈ s, f j)).trans (add_le_add (le_refl _) ih)

def mass (s : Finset V) : ℝ := ∏ v ∈ s, P.weight v

lemma mass_nonneg (s : Finset V) : 0 ≤ P.mass s :=
  Finset.prod_nonneg fun _ _ ↦ P.weight_nonneg _

/-- A hypergraph has `k` pairwise vertex-disjoint supports among its active
members. -/
def Packs (E : Finset ι) (vars : ι → Finset V) (k : ℕ) : Set Ω := {ω |
  ∃ M ⊆ E, (M : Set ι).PairwiseDisjoint vars ∧
    (∀ e ∈ M, vars e ⊆ P.outcome ω) ∧ k ≤ M.card }

/-- Disjointness lemma without a factorial (useful when the mean is exponentially
small). -/
theorem prob_Packs_le (E : Finset ι) (vars : ι → Finset V) (k : ℕ) :
    P.prob (P.Packs E vars k) ≤ (∑ e ∈ E, P.mass (vars e)) ^ k := by
  classical
  let ev (i : ℕ) (r : Finset V) : Set Ω := {ω | r ⊆ P.outcome ω ∧
    ∃ M ⊆ E, (M : Set ι).PairwiseDisjoint vars ∧
      (∀ e ∈ M, vars e ⊆ P.outcome ω ∧ Disjoint r (vars e)) ∧ i ≤ M.card }
  have aux (i) : ∀ r, P.prob (ev i r) ≤ P.mass r * (∑ e ∈ E, P.mass (vars e)) ^ i := by
    induction i with
    | zero =>
      intro r
      simpa [mass] using (P.mono (show ev 0 r ⊆ {ω | r ⊆ P.outcome ω} from fun _ h => h.1)).trans
        (P.cylinder r)
    | succ i ih =>
      intro r
      let F := E.filter fun e => Disjoint r (vars e)
      have hcov : ev (i+1) r ⊆ ⋃ e ∈ F, ev i (r ∪ vars e) := by
        intro ω hh
        obtain ⟨hr,M,hME,hdis,hal,hsize⟩ := hh
        have hMn : M.Nonempty := card_pos.mp (by omega)
        obtain ⟨e,he⟩ := hMn
        obtain ⟨hOn,hrE⟩ := hal e he
        refine Set.mem_iUnion_of_mem e (Set.mem_iUnion_of_mem ?_ ?_)
        · exact Finset.mem_filter.mpr ⟨hME he,hrE⟩
        · refine ⟨Finset.union_subset hr hOn, M.erase e, (erase_subset e M).trans hME,
            hdis.subset (by simp), ?_, ?_⟩
          · intro f hf
            obtain ⟨hne,hf'⟩ := mem_erase.mp hf
            exact ⟨(hal f hf').1, Finset.disjoint_union_left.mpr ⟨(hal f hf').2,hdis he hf' hne.symm⟩⟩
          · rw [card_erase_of_mem he]; omega
      calc
        _ ≤ _ := P.mono hcov
        _ ≤ _ := P.biUnion_le F _
        _ ≤ ∑ e ∈ F, (P.mass r * (∑ j ∈ E, P.mass (vars j)) ^ i) * P.mass (vars e) := by
          apply Finset.sum_le_sum
          intro e he
          have hdis : Disjoint r (vars e) := (mem_filter.mp (show e ∈ E.filter _ from he)).2
          simpa [mass, Finset.prod_union hdis, mul_comm, mul_left_comm, mul_assoc] using ih (r ∪ vars e)
        _ = (P.mass r * (∑ j ∈ E, P.mass (vars j)) ^ i) * ∑ e ∈ F, P.mass (vars e) := by rw [Finset.mul_sum]
        _ ≤ _ := by
          rw [pow_succ, ← mul_assoc]
          apply mul_le_mul_of_nonneg_left
          · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => P.mass_nonneg _)
          · exact mul_nonneg (P.mass_nonneg _) (pow_nonneg (sum_nonneg fun _ _ => P.mass_nonneg _) _)
  have hsub : P.Packs E vars k ⊆ ev k ∅ := by
    intro ω hh
    obtain ⟨M,hME,hdis,hal,hsize⟩ := hh
    exact ⟨empty_subset _, M,hME,hdis,fun e he => ⟨hal e he,by simp⟩,hsize⟩
  simpa [mass] using (P.mono hsub).trans (aux k ∅)


lemma mass_union (r s : Finset V) : P.mass (r ∪ s) = P.mass r * P.mass (s \ r) := by
  have hd : Disjoint r (s \ r) := disjoint_sdiff_self_right
  have he : r ∪ (s \ r) = r ∪ s := by ext; simp
  simpa only [he, mass] using Finset.prod_union (f := P.weight) hd

/-- Expected number of candidate active wedges. -/
lemma wedge_mass_le (E : Finset ι) (vars : ι → Finset V) (ζ : ℝ)
    (hextra : ∀ e ∈ E,
      (∑ f ∈ E, if e ≠ f ∧ ¬Disjoint (vars e) (vars f) then P.mass (vars f \ vars e) else 0) ≤ ζ) :
    (∑ z ∈ Wedges E vars, P.mass (WVars vars z)) ≤ (∑ e ∈ E, P.mass (vars e)) * ζ := by
  classical
  rw [Wedges, Finset.sum_filter, Finset.sum_product, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro e he
  have hsum : (∑ f ∈ E, if e ≠ f ∧ ¬Disjoint (vars e) (vars f) then P.mass (WVars vars (e,f)) else 0) =
      P.mass (vars e) * ∑ f ∈ E, if e ≠ f ∧ ¬Disjoint (vars e) (vars f) then P.mass (vars f \ vars e) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    split_ifs <;> simp [WVars,P.mass_union]
  exact hsum.le.trans (mul_le_mul_of_nonneg_left (hextra e he) (P.mass_nonneg _))

/-- The selected candidate edges. -/
def chosen (E : Finset ι) (vars : ι → Finset V) (ω : Ω) : Finset ι :=
  E.filter fun e => vars e ⊆ P.outcome ω

def incident (E : Finset ι) (vars : ι → Finset V) (v : V) : Finset ι :=
  E.filter fun e => v ∈ vars e

/-- Probability of a star of degree at least `T` at a specified vertex. For
simple graph edges the other endpoints of the incident edges are distinct. -/
theorem star_le (E : Finset ι) (vars : ι → Finset V) (v : V) (T : ℕ)
    (hd : (incident E vars v : Set ι).PairwiseDisjoint (fun e => vars e \ {v})) :
    P.prob {ω | T ≤ (incident (P.chosen E vars ω) vars v).card} ≤
      (∑ e ∈ incident E vars v, P.mass (vars e \ {v})) ^ T := by
  apply le_trans (P.mono ?_) (P.prob_Packs_le (incident E vars v) (fun e => vars e \ {v}) T)
  intro ω hh
  let M := incident (P.chosen E vars ω) vars v
  have hsub : M ⊆ incident E vars v := by
    intro e he
    simp only [M, incident, chosen, mem_filter] at he ⊢
    exact ⟨he.1.1, he.2⟩
  refine ⟨M,hsub,hd.subset (by exact_mod_cast hsub),?_,hh⟩
  intro e he
  simp only [M, incident, chosen, mem_filter] at he
  exact Finset.sdiff_subset.trans he.1.2

/-- Failure of the assertion that one can discard at most `h` selected edges
and obtain a matching of the others. -/
def NoTrim (E : Finset ι) (vars : ι → Finset V) (h : ℕ) : Set Ω := {ω |
  ¬ ∃ M ⊆ P.chosen E vars ω, (M : Set ι).PairwiseDisjoint vars ∧ ((P.chosen E vars ω) \ M).card ≤ h }

/-- Sparse-graph matching approximation probability, uniform for a nearly
independent candidate graph with exponentially small neighbor activation cost.
It is enough to choose `T k` growing sufficiently slowly while making each
of the displayed powers dominate any required union bound. -/
theorem noTrim_le (E : Finset ι) (vars : ι → Finset V) (U : Finset V) (T k b : ℕ)
    (hU : ∀ e ∈ E, vars e ⊆ U) (hvars : ∀ e ∈ E, (vars e).card ≤ b)
    (hstar : ∀ v ∈ U, (incident E vars v : Set ι).PairwiseDisjoint (fun e => vars e \ {v})) :
    P.prob (P.NoTrim E vars (2 * b * k * T)) ≤
      (∑ v ∈ U.filter (fun v => T < (incident E vars v).card),
        (∑ e ∈ incident E vars v, P.mass (vars e \ {v})) ^ (T+1)) +
      (∑ z ∈ Wedges E vars, P.mass (WVars vars z)) ^ k := by
  classical
  let B (v) : Set Ω := {ω | T+1 ≤ (incident (P.chosen E vars ω) vars v).card}
  let Q := U.filter fun v => T < (incident E vars v).card
  have hcov : P.NoTrim E vars (2*b*k*T) ⊆ (⋃ v ∈ Q, B v) ∪ P.Packs (Wedges E vars) (WVars vars) k := by
    intro ω hh
    by_cases hB : ω ∈ ⋃ v ∈ Q, B v
    · exact Or.inl hB
    right
    let S := P.chosen E vars ω
    have hSE : S ⊆ E := Finset.filter_subset _ _
    have hdeg (v : V) : (S.filter (fun e => v ∈ vars e)).card ≤ T := by
      by_contra! h
      have hn : (S.filter (fun e => v ∈ vars e)).Nonempty := card_pos.mp (by omega)
      obtain ⟨e,he⟩ := hn
      obtain ⟨hes,hev⟩ := Finset.mem_filter.mp he
      have hcut : T < (incident E vars v).card := lt_of_lt_of_le h (Finset.card_le_card (by
        intro f hf
        exact mem_filter.mpr ⟨hSE (mem_filter.mp hf).1, (mem_filter.mp hf).2⟩))
      exact hB (Set.mem_iUnion_of_mem v (Set.mem_iUnion_of_mem (mem_filter.mpr ⟨hU e (hSE hes) hev, hcut⟩) h))
    rcases matching_or_wedges S vars T k b hdeg (fun e he => hvars e (hSE he)) with hM | hF
    · exact (hh hM).elim
    · obtain ⟨F,hFs,hd,hk⟩ := hF
      refine ⟨F,?_,hd,?_,hk⟩
      · intro z hz
        obtain ⟨hzz,hs⟩ := mem_filter.mp (show z ∈ (S ×ˢ S).filter _ from hFs hz)
        obtain ⟨h1,h2⟩ := mem_product.mp hzz
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hSE h1, hSE h2⟩, hs⟩
      · intro z hz
        obtain ⟨hzz,_⟩ := mem_filter.mp (show z ∈ (S ×ˢ S).filter _ from hFs hz)
        obtain ⟨h1,h2⟩ := mem_product.mp hzz
        exact union_subset (mem_filter.mp (show z.1 ∈ E.filter _ from h1)).2 (mem_filter.mp (show z.2 ∈ E.filter _ from h2)).2
  apply le_trans (P.mono hcov) ((P.union _ _).trans _)
  exact add_le_add ((P.biUnion_le Q B).trans (Finset.sum_le_sum (fun v hv => P.star_le E vars v _ (hstar v (mem_filter.mp hv).1))))
    (P.prob_Packs_le _ _ _)

/-- A consequence for sparse-event far tails where the edge mass itself is
very small. It also includes a cutoff for degree-one keys in the star bound. -/
theorem tail_le (E : Finset ι) (vars : ι → Finset V) (U : Finset V) (T k b t : ℕ)
    (hU : ∀ e ∈ E, vars e ⊆ U) (hvars : ∀ e ∈ E, (vars e).card ≤ b)
    (hstar : ∀ v ∈ U, (incident E vars v : Set ι).PairwiseDisjoint (fun e => vars e \ {v})) :
    P.prob {ω | 2*b*k*T + t ≤ (P.chosen E vars ω).card} ≤
      (∑ v ∈ U.filter (fun v => T < (incident E vars v).card),
        (∑ e ∈ incident E vars v, P.mass (vars e \ {v})) ^ (T+1)) +
      (∑ z ∈ Wedges E vars, P.mass (WVars vars z)) ^ k + (∑ e ∈ E, P.mass (vars e)) ^ t := by
  apply le_trans (P.mono (show {ω | 2*b*k*T+t ≤ (P.chosen E vars ω).card} ⊆
      P.NoTrim E vars (2*b*k*T) ∪ P.Packs E vars t from ?_)) ((P.union _ _).trans _)
  · intro ω hh
    by_cases hc : ω ∈ P.NoTrim E vars (2*b*k*T)
    · exact Or.inl hc
    right
    obtain ⟨M,hMs,hd,hdel⟩ := not_not.mp hc
    have he0 := Finset.card_sdiff_add_card_eq_card hMs
    change 2*b*k*T+t ≤ _ at hh
    exact ⟨M,hMs.trans (Finset.filter_subset _ _),hd,
      fun e he => (mem_filter.mp (show e ∈ E.filter _ from hMs he)).2,by omega⟩
  · exact add_le_add (P.noTrim_le E vars U T k b hU hvars hstar) (P.prob_Packs_le _ _ _)

omit [DecidableEq ι] in
/-- The star-disjointness assumption holds for any simple graph given by its
2-element supports, or indeed any linear hypergraph. -/
lemma stars_of_linear (E : Finset ι) (vars : ι → Finset V)
    (hlin : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → (vars e ∩ vars f).card ≤ 1) (v : V) :
    (incident E vars v : Set ι).PairwiseDisjoint (fun e => vars e \ {v}) := by
  intro e he f hf hne
  change Disjoint (vars e \ {v}) (vars f \ {v})
  rw [Finset.disjoint_left]
  intro x hx hy
  obtain ⟨he1,he2⟩ := mem_filter.mp (show e ∈ E.filter _ from he)
  obtain ⟨hf1,hf2⟩ := mem_filter.mp (show f ∈ E.filter _ from hf)
  obtain ⟨hx1,hx2⟩ := mem_sdiff.mp hx
  have hxv : x ≠ v := by simpa using hx2
  have hsub : {x,v} ⊆ vars e ∩ vars f := by simpa [Finset.insert_subset_iff, he2,hf2,hx1] using (mem_sdiff.mp hy).1
  have hh := (Finset.card_le_card hsub).trans (hlin e he1 f hf1 hne)
  simp [hxv] at hh

end SelLaw
end Erdos66.SparseGraph

namespace Erdos66.ProductBernoulli
open Finset
variable {V : Type*} [DecidableEq V]
open Erdos66.SparseGraph

/-- Instance of the vertex tail API for the explicit finite Bernoulli model. -/
noncomputable def selLaw (U : Finset V) (p : V → ℝ) (h : Legal p) : SelLaw V (Finset V) where
  outcome S := S
  prob := prob U p
  weight := p
  weight_nonneg v := (h v).1
  empty := by
    classical
    simpa [prob] using expect_const U p 0
  mono := by
    classical
    intro A B hAB
    apply expect_mono h
    intro s _
    change (if s ∈ A then 1 else 0 : ℝ) ≤ if s ∈ B then 1 else 0
    by_cases hA : s ∈ A
    · simp [hA,hAB hA]
    · simp [hA]; split_ifs <;> norm_num
  union := by
    classical
    intro A B
    unfold prob
    rw [← expect_add]
    apply expect_mono h
    intro s _
    simp only [Set.mem_union]
    split_ifs <;> norm_num <;> tauto
  cylinder := by
    classical
    intro s
    by_cases hs : s ⊆ U
    · have hx := expect_hit_mul hs p (fun _ => 1)
      have h1 : prob U p {ω | s ⊆ ω} = Expect U p (hit s) := by
        apply expect_congr
        intro T _
        by_cases hsT : s ⊆ T <;> simp [hsT,hit]
      rw [h1]; simpa [coeff] using hx.le
    · have he : prob U p {ω | s ⊆ ω} = 0 := by
        rw [← expect_const U p 0]; apply expect_congr
        intro T hT
        simp [show ¬s ⊆ T from fun ht => hs (ht.trans hT)]
      rw [he]; exact coeff_nonneg (fun i => (h i).1) _
end Erdos66.ProductBernoulli
