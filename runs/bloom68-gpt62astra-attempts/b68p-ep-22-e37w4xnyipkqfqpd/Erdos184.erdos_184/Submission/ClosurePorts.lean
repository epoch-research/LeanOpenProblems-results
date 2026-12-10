import Submission.ClosureCore

/-! # Assigning endpoint occurrences to distinct reserved spokes

A fan is an ordinary list of ports at each sender. In particular, it is fixed
*before* the path partition or its endpoint occurrences are known.
-/

namespace EG.Closure
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V]

/-- Directed spokes from `T` into `Q`. Multiplicity at `u` counts senders, since
a sender's ports form a finset. The rows outside `T` are irrelevant. -/
structure Fan (E : Edges V) (T Q : Finset V) (c R : ℕ) where
  ports : V → Finset V
  valid : ∀ x ∈ T, ∀ u ∈ ports x, u ∈ Q ∧ s(x,u) ∈ E
  enough : ∀ x ∈ T, c ≤ (ports x).card
  arrivals : ∀ u ∈ Q, (T.filter fun x => u ∈ ports x).card ≤ R

namespace Fan
variable {E H : Edges V} {T Q W : Finset V} {c R : ℕ} (f : Fan E T Q c R)

/-- Reserve just `c` of the supplied spokes in each relevant row. Surplus
choices need not be removed from the base graph. -/
def reserve (x : V) : Finset V := if hx : x ∈ T then
  (exists_subset_card_eq (f.enough x hx)).choose else ∅

theorem reserve_spec {x : V} (hx : x ∈ T) : f.reserve x ⊆ f.ports x ∧ (f.reserve x).card = c := by
  rw [reserve,dif_pos hx]; exact (exists_subset_card_eq (f.enough x hx)).choose_spec

theorem reserve_valid {x u : V} (hx : x ∈ T) (hu : u ∈ f.reserve x) : u ∈ Q ∧ s(x,u) ∈ E :=
  f.valid _ hx _ ((f.reserve_spec hx).1 hu)

/-- Undirected edges removed from the base graphs for this fan. -/
def edges : Edges V := T.biUnion (fun x => (f.reserve x).image (fun u => s(x,u)))

theorem mem_edges {e : Sym2 V} : e ∈ f.edges ↔ ∃ x ∈ T, ∃ u ∈ f.reserve x, s(x,u) = e := by
  simp [edges]

theorem edge_mem {x u : V} (hx : x ∈ T) (hu : u ∈ f.reserve x) : s(x,u) ∈ f.edges :=
  f.mem_edges.mpr ⟨x,hx,u,hu,rfl⟩

theorem edges_sub : f.edges ⊆ E := by
  intro e he; obtain ⟨x,hx,u,hu,rfl⟩ := f.mem_edges.mp he; exact (f.reserve_valid hx hu).2

theorem card_edges : f.edges.card ≤ c * T.card := calc
  _ ≤ ∑ x ∈ T, ((f.reserve x).image (fun u => s(x,u))).card := card_biUnion_le
  _ ≤ ∑ _x ∈ T, c := sum_le_sum (fun x hx => card_image_le.trans_eq (f.reserve_spec hx).2)
  _ = _ := by simp [Nat.mul_comm]

theorem disjoint_within (h : Disjoint T W ∨ Disjoint Q W) : Disjoint f.edges (within H W) := by
  apply disjoint_left.mpr; intro e he hm
  obtain ⟨x,hx,u,hu,rfl⟩ := f.mem_edges.mp he
  obtain ⟨_,hx',hu'⟩ := mem_within.mp hm
  exact h.elim (fun hs => disjoint_left.mp hs hx hx')
    (fun hs => disjoint_left.mp hs (f.reserve_valid hx hu).1 hu')

/-- Assign arbitrary indexed *occurrences* to spokes. Injection holds for the
undirected edges, not just for their ordered presentations. For a fixed port,
its arrival fiber injects into the senders listing it. -/
theorem assign {ι : Type*} (J : Finset ι) (src : ι → V) (hTQ : Disjoint T Q)
    (hsrc : ∀ i ∈ J, src i ∈ T) (hcap : ∀ x ∈ T, (J.filter fun i => src i = x).card ≤ c) :
    ∃ p : ι → V, (∀ i ∈ J, p i ∈ f.reserve (src i)) ∧
      Set.InjOn (fun i => s(src i,p i)) J ∧ ∀ u ∈ Q, (J.filter fun i => p i = u).card ≤ R := by
  classical
  let F (x : V) := J.filter (fun j => src j = x)
  have emb (x : V) (hx : x ∈ T) : Nonempty (F x ↪ f.reserve x) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa only [Fintype.card_coe,(f.reserve_spec hx).2,F] using hcap x hx
  let g (x : V) (hx : x ∈ T) := (emb x hx).some
  let p (j : ι) : V := if hj : j ∈ J then
    (g (src j) (hsrc _ hj) ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩).val else src j
  have local_eq (x : V) (hx : x ∈ T) (j : F x) : p j.val = (g x hx j).val := by
    obtain ⟨j,hj⟩ := j
    obtain ⟨hm,rfl⟩ := mem_filter.mp hj
    simp [p,hm]
  have allowed {j} (hj : j ∈ J) : p j ∈ f.reserve (src j) := by
    simp only [p,dif_pos hj]; exact Subtype.property _
  have det {i j : ι} (hi : i ∈ J) (hj : j ∈ J) (hs : src i = src j) (hp : p i = p j) : i = j := by
    let i' : F (src i) := ⟨i,mem_filter.mpr ⟨hi,rfl⟩⟩
    let j' : F (src i) := ⟨j,mem_filter.mpr ⟨hj,hs.symm⟩⟩
    have he : g _ (hsrc i hi) i' = g _ (hsrc i hi) j' := Subtype.ext <|
      (local_eq _ (hsrc i hi) i').symm.trans (hp.trans (local_eq _ (hsrc i hi) j'))
    exact congrArg Subtype.val ((g _ (hsrc i hi)).injective he)
  refine ⟨p,fun _ hj => allowed hj,?_,?_⟩
  · intro i hi j hj he
    rcases Sym2.eq_iff.mp he with ⟨hs,hp⟩ | ⟨hs,_⟩
    · exact det hi hj hs hp
    · exact (disjoint_left.mp hTQ (hsrc _ hi) (hs ▸ (f.reserve_valid (hsrc _ hj) (allowed hj)).1)).elim
  · intro u hu
    refine le_trans (card_le_card_of_injOn src (t := T.filter (fun x => u ∈ f.ports x)) ?_ ?_) (f.arrivals _ hu)
    · intro i hi; obtain ⟨hj,he⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hsrc _ hj,he ▸ (f.reserve_spec (hsrc _ hj)).1 (allowed hj)⟩
    · intro i hi j hj he; obtain ⟨hi',hpi⟩ := mem_filter.mp hi; obtain ⟨hj',hpj⟩ := mem_filter.mp hj
      exact det hi' hj' he (hpi.trans hpj.symm)

private theorem card_tokens (I : Finset ℕ) (g : ℕ ⊕ ℕ → V) (x : V) :
    ((I.disjSum I).filter fun j => g j = x).card =
      (I.filter fun i => g (.inl i) = x).card + (I.filter fun i => g (.inr i) = x).card := by
  rw [← card_disjSum]; congr 1; ext (i | i) <;> simp

/-- Assign both ends of every request in a batch. Using a disjoint sum of the
left and right tokens ensures that even an equal-port pair consumes *two* arrivals. -/
theorem assignPairs {I : Finset ℕ} {a b : ℕ → V} (hTQ : Disjoint T Q)
    (ht : ∀ i ∈ I, a i ∈ T ∧ b i ∈ T)
    (hc : ∀ x ∈ T, (I.filter fun i => a i = x).card + (I.filter fun i => b i = x).card ≤ c) :
    ∃ u v : ℕ → V,
      (∀ i ∈ I, u i ∈ Q ∧ v i ∈ Q ∧ s(a i,u i) ∈ f.edges ∧ s(b i,v i) ∈ f.edges) ∧
      (I : Set ℕ).PairwiseDisjoint (fun i => ({s(a i,u i),s(b i,v i)} : Edges V)) ∧
      ∀ x ∈ Q, (I.filter fun i => u i = x).card + (I.filter fun i => v i = x).card ≤ R := by
  let src := Sum.elim a b
  have hs (j : ℕ ⊕ ℕ) (hj : j ∈ I.disjSum I) : src j ∈ T := by
    cases j with
    | inl i => exact (ht i (inl_mem_disjSum.mp hj)).1
    | inr i => exact (ht i (inr_mem_disjSum.mp hj)).2
  obtain ⟨p,hal,hinj,hload⟩ := f.assign (I.disjSum I) src hTQ hs
    (fun x hx => (card_tokens I src x).trans_le (hc x hx))
  refine ⟨fun i => p (.inl i),fun i => p (.inr i),?_,?_,
    fun x hx => (card_tokens I p x).symm.trans_le (hload x hx)⟩
  · intro i hi
    have hl := hal (.inl i) (inl_mem_disjSum.mpr hi)
    have hr := hal (.inr i) (inr_mem_disjSum.mpr hi)
    obtain ⟨ha,hb⟩ := ht i hi
    exact ⟨(f.reserve_valid ha hl).1,(f.reserve_valid hb hr).1,f.edge_mem ha hl,f.edge_mem hb hr⟩
  · intro i hi j hj hne
    apply disjoint_left.mpr; intro e he hd
    have key (t t' : ℕ ⊕ ℕ) (h : t ∈ I.disjSum I) (h' : t' ∈ I.disjSum I)
        (eq : s(src t,p t) = s(src t',p t')) : Sum.elim id id t = Sum.elim id id t' :=
      congrArg (Sum.elim id id) (hinj h h' eq)
    simp only [mem_insert,mem_singleton] at he hd
    rcases he with hl | hr <;> rcases hd with hl' | hr'
    · exact hne (key (.inl i) (.inl j) (by simpa) (by simpa) (hl.symm.trans hl'))
    · exact hne (key (.inl i) (.inr j) (by simpa) (by simpa) (hl.symm.trans hr'))
    · exact hne (key (.inr i) (.inl j) (by simpa) (by simpa) (hr.symm.trans hl'))
    · exact hne (key (.inr i) (.inr j) (by simpa) (by simpa) (hr.symm.trans hr'))

end Fan
end
end EG.Closure
