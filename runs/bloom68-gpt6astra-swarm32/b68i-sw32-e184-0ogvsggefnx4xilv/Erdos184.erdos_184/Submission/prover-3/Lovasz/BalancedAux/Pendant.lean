import Submission.Lovasz.AllOdd

/-! Attaching pendant vertices and contracting their edges in simple paths. -/

open SimpleGraph
open scoped BigOperators

namespace Lovasz.BalancedAux

set_option backward.isDefEq.respectTransparency false

variable {V : Type*}

/-- Attach one new leaf at each vertex satisfying `S`. -/
def pendantGraph (G : SimpleGraph V) (S : V → Prop) :
    SimpleGraph (V ⊕ {v // S v}) where
  Adj a b := match a, b with
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr v => u = v.val
    | .inr u, .inl v => u.val = v
    | .inr _, .inr _ => False
  symm := ⟨by
    intro a b h
    cases a <;> cases b
    · exact h.symm
    · exact h.symm
    · exact h.symm
    · exact h⟩
  loopless := ⟨by
    intro a
    cases a with
    | inl v => exact G.irrefl
    | inr v => exact not_false⟩

/-- The retraction that sends every new leaf to its parent. -/
def root {S : V → Prop} : V ⊕ {v // S v} → V
  | .inl v => v
  | .inr v => v.val

@[simp] lemma root_inl {S : V → Prop} (v : V) : root (S := S) (.inl v) = v := rfl
@[simp] lemma root_inr {S : V → Prop} (v : {v // S v}) :
    root (S := S) (.inr v) = v.val := rfl

@[simp] lemma pendant_adj_inl_inl (G : SimpleGraph V) (S : V → Prop) (u v : V) :
    (pendantGraph G S).Adj (.inl u) (.inl v) ↔ G.Adj u v := Iff.rfl

@[simp] lemma pendant_adj_inl_inr (G : SimpleGraph V) (S : V → Prop)
    (u : V) (v : {v // S v}) :
    (pendantGraph G S).Adj (.inl u) (.inr v) ↔ u = v.val := Iff.rfl

@[simp] lemma pendant_adj_inr_inl (G : SimpleGraph V) (S : V → Prop)
    (u : {v // S v}) (v : V) :
    (pendantGraph G S).Adj (.inr u) (.inl v) ↔ u.val = v := Iff.rfl

@[simp] lemma pendant_adj_inr_inr (G : SimpleGraph V) (S : V → Prop)
    (u v : {v // S v}) : ¬ (pendantGraph G S).Adj (.inr u) (.inr v) := id

/-- Contracting pendant edges preserves simplicity. The extra support assertion is
what rules out repetitions after contracting, even though `root` is not injective. -/
lemma contract_walk (G : SimpleGraph V) (S : V → Prop)
    {a b : V ⊕ {v // S v}} (p : (pendantGraph G S).Walk a b) :
    ∃ q : G.Walk (root a) (root b),
      (∀ u v, s(u, v) ∈ q.edges ↔ s(Sum.inl u, Sum.inl v) ∈ p.edges) ∧
      (∀ x, x ∈ q.support → Sum.inl x ∈ p.support ∨
        ∃ e : {v // S v}, a = Sum.inr e ∧ e.val = x) ∧
      (p.IsPath → q.IsPath) := by
  induction p with
  | @nil z =>
    refine ⟨.nil, by simp, ?_, fun _ => Walk.IsPath.nil⟩
    intro x hx
    have hx : x = root z := by simpa using hx
    subst x
    cases z with
    | inl v => exact Or.inl (by simp)
    | inr v => exact Or.inr ⟨v, rfl, rfl⟩
  | @cons a b c h p ih =>
    obtain ⟨q, he, hs, hq⟩ := ih
    cases a with
    | inl u =>
      cases b with
      | inl v =>
        refine ⟨q.cons h, ?_, ?_, ?_⟩
        · intro x y
          simp only [Walk.edges_cons, List.mem_cons, he]
          simp
        · intro x hx
          simp only [Walk.support_cons, List.mem_cons] at hx ⊢
          rcases hx with rfl | hx
          · exact Or.inl (Or.inl rfl)
          · rcases hs x hx with hx | ⟨e, hbad, _⟩
            · exact Or.inl (Or.inr hx)
            · cases hbad
        · intro hp
          apply (hq hp.of_cons).cons
          intro hu
          rcases hs u hu with hu | ⟨e, hbad, _⟩
          · exact (Walk.cons_isPath_iff h p).mp hp |>.2 hu
          · cases hbad
      | inr v =>
        have huv : u = v.val := h
        refine ⟨q.copy huv.symm rfl, ?_, ?_, ?_⟩
        · intro x y
          simp [he]
        · intro x hx
          have hx : x ∈ q.support := by simpa using hx
          rcases hs x hx with hx | ⟨e, hve, hex⟩
          · exact Or.inl (by simp [hx])
          · have hve : v = e := Sum.inr.inj hve
            subst e
            exact Or.inl (by simp [← hex, ← huv])
        · intro hp
          simpa using hq hp.of_cons
    | inr u =>
      cases b with
      | inl v =>
        have huv : u.val = v := h
        refine ⟨q.copy huv.symm rfl, ?_, ?_, ?_⟩
        · intro x y
          simp [he]
        · intro x hx
          have hx : x ∈ q.support := by simpa using hx
          rcases hs x hx with hx | ⟨e, hbad, _⟩
          · exact Or.inl (by simp [hx])
          · cases hbad
        · intro hp
          simpa using hq hp.of_cons
      | inr v => exact h.elim

private noncomputable local instance (priority := 2000) pendantAdjDecidable
    {W : Type*} (G : SimpleGraph W) : DecidableRel G.Adj :=
  fun _ _ => Classical.propDecidable _

variable [Fintype V] [DecidableEq V]

open scoped Classical in
lemma degree_inl_of_mem (G : SimpleGraph V) (S : V → Prop) [DecidablePred S] (v : V) (hv : S v) :
    (pendantGraph G S).degree (.inl v) = G.degree v + 1 := by
  classical
  have hn : (pendantGraph G S).neighborFinset (.inl v) =
      insert (.inr ⟨v, hv⟩) ((G.neighborFinset v).image Sum.inl) := by
    ext w
    cases w with
    | inl w => simp
    | inr w => simp [Subtype.ext_iff, eq_comm]
  rw [← card_neighborFinset_eq_degree, hn, Finset.card_insert_of_notMem]
  · rw [Finset.card_image_of_injective _ Sum.inl_injective]
    rfl
  · simp

open scoped Classical in
lemma degree_inl_of_not_mem (G : SimpleGraph V) (S : V → Prop) [DecidablePred S] (v : V) (hv : ¬S v) :
    (pendantGraph G S).degree (.inl v) = G.degree v := by
  classical
  have hn : (pendantGraph G S).neighborFinset (.inl v) =
      (G.neighborFinset v).image Sum.inl := by
    ext w
    cases w with
    | inl w => simp
    | inr w =>
      simp only [mem_neighborFinset, pendant_adj_inl_inr, Finset.mem_image,
        Sum.inl_ne_inr, and_false, exists_false, iff_false]
      intro h
      exact hv (h ▸ w.property)
  rw [← card_neighborFinset_eq_degree, hn,
    Finset.card_image_of_injective _ Sum.inl_injective]
  rfl

open scoped Classical in
omit [DecidableEq V] in
lemma degree_inr (G : SimpleGraph V) (S : V → Prop) [DecidablePred S] (v : {v // S v}) :
    (pendantGraph G S).degree (.inr v) = 1 := by
  classical
  apply degree_eq_one_iff_existsUnique_adj.mpr
  refine ⟨.inl v.val, rfl, ?_⟩
  intro w hw
  cases w with
  | inl w => exact congrArg Sum.inl hw.symm
  | inr w => exact hw.elim

open scoped Classical in
lemma pendant_all_odd (G : SimpleGraph V) :
    ∀ w, Odd ((pendantGraph G (fun v => Even (G.degree v))).degree w) := by
  classical
  intro w
  cases w with
  | inl v =>
    by_cases hv : Even (G.degree v)
    · rw [degree_inl_of_mem G (fun v => Even (G.degree v)) v hv]
      exact hv.add_odd (by decide : Odd 1)
    · rw [degree_inl_of_not_mem G (fun v => Even (G.degree v)) v hv]
      exact Nat.not_even_iff_odd.mp hv
  | inr v => simpa only [degree_inr] using (by decide : Odd 1)

end Lovasz.BalancedAux
