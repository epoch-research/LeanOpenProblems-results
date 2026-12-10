import FormalConjecturesUtil

/-! # Edge-disjoint path systems from interval-shrinking partial routings -/

open SimpleGraph
open scoped Classical
set_option maxHeartbeats 1200000
universe u v
namespace EGPaths

/-- A decomposition into nonempty simple paths, together with explicit path indices. -/
structure PathSystem {V : Type u} (G : SimpleGraph V) (I : Type v) where
  src : I → V
  dst : I → V
  path : ∀ i, G.Walk (src i) (dst i)
  simple : ∀ i, (path i).IsPath
  nontrivial : ∀ i, ¬ (path i).Nil
  uniquePath : ∀ e ∈ G.edgeSet, ∃! i : I, e ∈ (path i).edges

/-- A partial routing: each directed edge has at most one predecessor/successor.
The successor's window lies inside this edge's window and omits its tail. -/
structure PartialRoute {V : Type u} (G : SimpleGraph V) (A : Type v) where
  dart : A → G.Dart
  uniqueDart : ∀ e ∈ G.edgeSet, ∃! a, (dart a).edge = e
  link : A → A → Prop
  succ_unique : ∀ {a b c}, link a b → link a c → b = c
  pred_unique : ∀ {a b c}, link a c → link b c → a = b
  joins : ∀ {a b}, link a b → (dart a).snd = (dart b).fst
  window : A → Finset V
  fst_mem : ∀ a, (dart a).fst ∈ window a
  snd_mem : ∀ a, (dart a).snd ∈ window a
  nested : ∀ {a b}, link a b → window b ⊆ window a
  shrink : ∀ {a b}, link a b → (dart a).fst ∉ window b

namespace PartialRoute
variable {V : Type u} {G : SimpleGraph V} {A : Type v} (R : PartialRoute G A)

def IsStart (a : A) : Prop := ¬ ∃ b, R.link b a
def IsEnd (a : A) : Prop := ¬ ∃ b, R.link a b

lemma smaller {a b : A} (h : R.link a b) : (R.window b).card < (R.window a).card := by
  apply Finset.card_lt_card
  refine ⟨R.nested h, fun he ↦ ?_⟩
  exact R.shrink h (he (R.fst_mem _))

/-- The list of all directed edge indices in the run starting from this edge. -/
noncomputable def run (a : A) : List A :=
  if h : ∃ b, R.link a b then a :: run h.choose else [a]
termination_by (R.window a).card
decreasing_by exact R.smaller h.choose_spec

lemma run_cons {a b : A} (h : R.link a b) : R.run a = a :: R.run b := by
  classical
  rw [run]
  split_ifs with hx
  · rw [R.succ_unique hx.choose_spec h]
  · exact (hx ⟨_, h⟩).elim

lemma run_singleton {a : A} (ha : R.IsEnd a) : R.run a = [a] := by
  rw [run, dif_neg ha]

lemma mem_run_self (a : A) : a ∈ R.run a := by
  rw [run]; split <;> simp

lemma run_ne_nil (a : A) : R.run a ≠ [] := by
  have := R.mem_run_self a
  exact List.ne_nil_of_mem this

lemma head_run (a : A) : (R.run a).head (R.run_ne_nil a) = a := by
  suffices hh : (R.run a).head? = some a by simpa only [List.head?_eq_some_head (R.run_ne_nil a), Option.some.injEq] using hh
  rw [run]; split <;> simp

lemma chain_run (a : A) : (R.run a).IsChain R.link := by
  by_cases h : ∃ b, R.link a b
  · obtain ⟨b,hb⟩ := h
    rw [R.run_cons hb, List.isChain_cons]
    refine ⟨?_, chain_run b⟩
    simpa [List.head?_eq_some_head (R.run_ne_nil b), R.head_run b] using hb
  · rw [R.run_singleton h]; exact .singleton _
termination_by (R.window a).card
decreasing_by exact R.smaller hb

lemma last_end (a : A) : R.IsEnd ((R.run a).getLast (R.run_ne_nil a)) := by
  by_cases h : ∃ b, R.link a b
  · obtain ⟨b,hb⟩ := h
    simpa [R.run_cons hb, List.getLast_cons (R.run_ne_nil b)] using last_end b
  · simpa [R.run_singleton h, IsEnd] using h
termination_by (R.window a).card
decreasing_by exact R.smaller hb

lemma all_window {a b : A} (hb : b ∈ R.run a) : R.window b ⊆ R.window a := by
  by_cases h : ∃ y, R.link a y
  · obtain ⟨c,hc⟩ := h
    rw [R.run_cons hc, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact Finset.Subset.refl _
    · exact (all_window hb).trans (R.nested hc)
  · simpa [R.run_singleton h] using (show b = a by simpa [R.run_singleton h] using hb) ▸ (Finset.Subset.refl (R.window a))
termination_by (R.window a).card
decreasing_by exact R.smaller hc

lemma mem_run_cases {a c : A} (h : c ∈ R.run a) : c = a ∨ ∃ b, R.link b c ∧ b ∈ R.run a := by
  by_cases hx : ∃ b, R.link a b
  · obtain ⟨b,hb⟩ := hx
    rw [R.run_cons hb, List.mem_cons] at h
    rcases h with rfl | hr
    · exact Or.inl rfl
    rcases mem_run_cases hr with rfl | ⟨j,hj,hj'⟩
    · exact Or.inr ⟨_, hb, R.mem_run_self _⟩
    · exact Or.inr ⟨_,hj, by simp [R.run_cons hb, hj']⟩
  · exact Or.inl (by simpa [R.run_singleton hx] using h)
termination_by (R.window a).card
decreasing_by exact R.smaller hb

lemma mem_run_succ {a b c : A} (hb : b ∈ R.run a) (hbc : R.link b c) : c ∈ R.run a := by
  by_cases hx : ∃ y, R.link a y
  · obtain ⟨d,hd⟩ := hx
    rw [R.run_cons hd, List.mem_cons] at hb ⊢
    rcases hb with rfl | hb
    · exact Or.inr (R.succ_unique hd hbc ▸ R.mem_run_self _)
    · exact Or.inr (mem_run_succ hb hbc)
  · have he : b = a := by simpa [R.run_singleton hx] using hb
    exact (hx ⟨_,he ▸ hbc⟩).elim
termination_by (R.window a).card
decreasing_by exact R.smaller hd

lemma unique_start [Fintype V] (b : A) : ∃! a : {a : A // R.IsStart a}, b ∈ R.run a := by
  classical
  by_cases h : ∃ a, R.link a b
  · obtain ⟨a,ha⟩ := h
    obtain ⟨s,hs,hu⟩ := unique_start a
    refine ⟨s,R.mem_run_succ hs ha, ?_⟩
    intro t ht
    rcases R.mem_run_cases ht with hb | ⟨a',ha',ha'm⟩
    · exact (t.property ⟨a, hb ▸ ha⟩).elim
    · exact hu _ (R.pred_unique ha' ha ▸ ha'm)
  · refine ⟨⟨b,h⟩, R.mem_run_self _, fun y hy ↦ ?_⟩
    rcases R.mem_run_cases hy with hb | ⟨a,ha,_⟩
    · exact Subtype.ext hb.symm
    · exact (h ⟨_,ha⟩).elim
termination_by Fintype.card V - (R.window b).card
decreasing_by have := Finset.card_le_univ (R.window a); have := R.smaller ha; omega

/-- A path realization whose endpoint is the final dart of its maximal run. -/
lemma exists_walk (a : A) : ∃ z ∈ R.run a, R.IsEnd z ∧
    ∃ p : G.Walk (R.dart a).fst (R.dart z).snd,
      p.IsPath ∧ ¬p.Nil ∧ (∀ x ∈ p.support, x ∈ R.window a) ∧
        ∀ e, e ∈ p.edges ↔ ∃ b ∈ R.run a, (R.dart b).edge = e := by
  classical
  by_cases hx : ∃ b, R.link a b
  · obtain ⟨b,hb⟩ := hx
    obtain ⟨z,hz,he,p,hp,_,hw,hmem⟩ := exists_walk b
    have hjoin := R.joins hb
    let h := hjoin ▸ (R.dart a).adj
    refine ⟨z, ?_, he, p.cons h, (Walk.cons_isPath_iff _ _).mpr ⟨hp,?_⟩,
      Walk.not_nil_cons, ?_, ?_⟩
    · simp [R.run_cons hb,hz]
    · exact fun hm ↦ R.shrink hb (hw _ hm)
    · intro x hm
      rw [Walk.support_cons, List.mem_cons] at hm
      exact hm.elim (fun heq ↦ heq ▸ R.fst_mem a) (fun h' ↦ R.nested hb (hw _ h'))
    · intro e
      simp only [Walk.edges_cons, List.mem_cons, hmem, R.run_cons hb,
        ← hjoin, Dart.edge, Sym2.mk]
      grind
  · refine ⟨a,R.mem_run_self _,hx,.cons (R.dart a).adj .nil,?_,Walk.not_nil_cons,?_,?_⟩
    · simp [Walk.cons_isPath_iff]
    · intro x hm
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hm
      exact hm.elim (fun h ↦ h ▸ R.fst_mem a) (fun h ↦ h ▸ R.snd_mem a)
    · intro e
      simp [R.run_singleton hx, Dart.edge, eq_comm]
termination_by (R.window a).card
decreasing_by exact R.smaller hb

/-- An interval routing yields a path partition indexed by its sources. -/
lemma exists_pathSystem [Fintype V] : ∃ P : PathSystem G {a : A // R.IsStart a},
    (∀ i, P.src i = (R.dart i.1).fst) ∧
      ∃ z : {a : A // R.IsStart a} → {a : A // R.IsEnd a}, Function.Injective z ∧
        ∀ i, P.dst i = (R.dart (z i).1).snd := by
  classical
  choose z hz he p hp hn hw hm using R.exists_walk
  refine ⟨⟨_,_,fun i ↦ p i.1,fun i ↦ hp i.1, fun i ↦ hn i.1, ?_⟩,
    fun _ ↦ rfl, fun i ↦ ⟨z i.1, he _⟩, ?_, fun _ ↦ rfl⟩
  · intro e hee
    obtain ⟨a,ha,hu⟩ := R.uniqueDart e hee
    obtain ⟨s,hs,hsu⟩ := R.unique_start a
    refine ⟨s,(hm _ _).mpr ⟨a,hs,ha⟩, ?_⟩
    rintro t ht
    obtain ⟨b,hb,hbe⟩ := (hm _ _).mp ht
    exact hsu t (hu b hbe ▸ hb)
  · intro i j hij
    have hh : z i.1 = z j.1 := congrArg Subtype.val hij
    exact (R.unique_start (z j.1)).unique (hh ▸ hz i.1) (hz j.1)

end PartialRoute
end EGPaths
