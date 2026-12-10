import Submission.PathCountingEmbedding
import Submission.PathCountingOperations

/-! Finite collision-free root exchange: extend heavy short paths through a genuine core. -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Turan.PathCounting

open Finset SimpleGraph
attribute [local instance] Classical.propDecidable

/-- Bounded forbidden-set avoidance suffices to choose all edge paths
simultaneously, with distinct interiors. Endpoints are allowed to coincide. -/
theorem exists_disjoint_path_family {V E : Type*} [DecidableEq V]
    [Fintype E] [DecidableEq E] (G : SimpleGraph V) (k H : ℕ) (Z : Finset V)
    (left right : E → V)
    (hH : Z.card + Fintype.card E * (k - 1) ≤ H)
    (horacle : ∀ e (F : Finset V), F.card ≤ H →
      ∃ p : OrderedPath G k, p.first = left e ∧ p.last = right e ∧
        ∀ i, p.interior i ∉ F) :
    ∃ f : E → OrderedPath G k,
      (∀ e, (f e).first = left e ∧ (f e).last = right e) ∧
      (∀ e i, (f e).interior i ∉ Z) ∧
      Function.Injective (fun ei : E × Fin (k - 1) => (f ei.1).interior ei.2) := by
  classical
  have hbase : ∀ e, ∃ p : OrderedPath G k, p.first = left e ∧ p.last = right e := by
    intro e
    obtain ⟨p, hl, hr, _⟩ := horacle e ∅ (by simp)
    exact ⟨p, hl, hr⟩
  choose f₀ hf₀ using hbase
  have haux (S : Finset E) : ∃ f : E → OrderedPath G k,
      (∀ e, (f e).first = left e ∧ (f e).last = right e) ∧
      (∀ e ∈ S, ∀ i, (f e).interior i ∉ Z) ∧
      (∀ e ∈ S, ∀ e' ∈ S, ∀ i i', (f e).interior i = (f e').interior i' →
        e = e' ∧ i = i') := by
    induction S using Finset.induction_on with
    | empty => exact ⟨f₀, hf₀, by simp, by simp⟩
    | @insert e S he ih =>
      obtain ⟨f, hfend, hfZ, hfinj⟩ := ih
      let F := Z ∪ S.biUnion (fun e => (f e).interiorSet)
      have hF : F.card ≤ H := by
        calc
          F.card ≤ Z.card + (S.biUnion (fun e => (f e).interiorSet)).card := card_union_le _ _
          _ ≤ Z.card + ∑ e ∈ S, (f e).interiorSet.card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
          _ = Z.card + S.card * (k - 1) := by simp
          _ ≤ Z.card + Fintype.card E * (k - 1) := by
            exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (card_le_univ _)) _
          _ ≤ H := hH
      obtain ⟨p, hpl, hpr, hpF⟩ := horacle e F hF
      let f' := Function.update f e p
      have hnew (i) : p.interior i ∉ Z := fun hv => hpF i (mem_union_left _ hv)
      have hsep (e' : E) (he' : e' ∈ S) (i i') : p.interior i ≠ (f e').interior i' := by
        intro hh
        apply hpF i
        exact mem_union_right _ (mem_biUnion.mpr
          ⟨e', he', (OrderedPath.mem_interiorSet _ _).mpr ⟨i', hh.symm⟩⟩)
      refine ⟨f', ?_, ?_, ?_⟩
      · intro e'
        by_cases hh : e' = e
        · subst e'; simpa [f'] using And.intro hpl hpr
        · simpa [f', hh] using hfend e'
      · intro e' he' i
        rcases mem_insert.mp he' with rfl | he'
        · simpa [f'] using hnew i
        · have hh : e' ≠ e := fun hh => he (hh ▸ he')
          simpa [f', hh] using hfZ e' he' i
      · intro e₁ he₁ e₂ he₂ i₁ i₂ hh
        by_cases h₁ : e₁ = e <;> by_cases h₂ : e₂ = e
        · subst e₁; subst e₂
          simp only [f', Function.update_self] at hh
          exact ⟨rfl, p.interior_injective hh⟩
        · subst e₁
          have he₂' : e₂ ∈ S := (mem_insert.mp he₂).resolve_left h₂
          simp only [f', Function.update_self, Function.update_of_ne h₂] at hh
          exact False.elim (hsep e₂ he₂' i₁ i₂ hh)
        · subst e₂
          have he₁' : e₁ ∈ S := (mem_insert.mp he₁).resolve_left h₁
          simp only [f', Function.update_self, Function.update_of_ne h₁] at hh
          exact False.elim (hsep e₁ he₁' i₂ i₁ hh.symm)
        · have he₁' : e₁ ∈ S := (mem_insert.mp he₁).resolve_left h₁
          have he₂' : e₂ ∈ S := (mem_insert.mp he₂).resolve_left h₂
          simp only [f', Function.update_of_ne h₁, Function.update_of_ne h₂] at hh
          exact hfinj e₁ he₁' e₂ he₂' i₁ i₂ hh
  obtain ⟨f, hfend, hfZ, hfinj⟩ := haux univ
  refine ⟨f, hfend, fun e i => hfZ e (mem_univ _) i, ?_⟩
  intro ei ei' hh
  exact Prod.ext (hfinj ei.1 (mem_univ _) ei'.1 (mem_univ _) ei.2 ei'.2 hh).1
    (hfinj ei.1 (mem_univ _) ei'.1 (mem_univ _) ei.2 ei'.2 hh).2

/-- Complete a heavy `j`-path to a `(j+l)`-path by growing its last `l` edges
inside the actual minimum-degree core. This is the parity-sensitive root-exchange
step, including the zero-arm case `l=0`. -/
theorem complete_heavy_path_through_core {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (color : V → Bool)
    (hc : Turan.ProperBoolColor G color) (j l D H : ℕ) (hj : 0 < j)
    (P : Finset (OrderedPath G j)) (hP : ProperSegmentBound G P D)
    (C F : Finset V) (hF : F.card ≤ H) (side : Bool) (a b : V)
    (ha : a ∉ C) (hb : b ∈ C) (hcb : color b = toggleColor l side)
    (hdeg : ∀ v ∈ C, H + l < (C.filter (G.Adj v)).card)
    (hheavy : ∀ y ∈ C, color y = side →
      (H + l + 1) * (j - 1) * D ^ 2 <
        (P.filter (fun p => p.first = a ∧ p.last = y)).card) :
    ∃ p : OrderedPath G (j + l), p.first = a ∧ p.last = b ∧
      ∀ i, p.interior i ∉ F := by
  obtain ⟨q, hqb, hqC, hqF⟩ := exists_fresh_path_in_core G C F l
    (fun v hv => lt_of_le_of_lt (Nat.add_le_add_right hF _) (hdeg v hv)) b hb
  have hyC : q.last ∈ C := hqC ((OrderedPath.mem_support _ _).mpr ⟨Fin.last _, rfl⟩)
  have hycol : color q.last = side := by
    rw [path_color_last hc l q, hqb, hcb, toggleColor_twice]
  have hcard : (F ∪ q.support).card ≤ H + l + 1 := by
    calc
      (F ∪ q.support).card ≤ F.card + q.support.card := card_union_le _ _
      _ = F.card + (l + 1) := by rw [OrderedPath.card_support]
      _ ≤ H + l + 1 := by omega
  have hm : (F ∪ q.support).card * (j - 1) * D ^ 2 <
      (P.filter (fun p => p.first = a ∧ p.last = q.last)).card := by
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard))
      (hheavy q.last hyC hycol)
  obtain ⟨p, hp, hpa, hpy, hpF⟩ := exists_path_avoiding P hP a q.last (F ∪ q.support) hm
  have hjoin : p.last = q.reverse.first := by simpa using hpy
  have hfirst : p.first ∉ q.reverse.support := by
    rw [OrderedPath.support_reverse, hpa]
    exact fun hh => ha (hqC hh)
  have hint : ∀ i, p.interior i ∉ q.reverse.support := by
    intro i hi
    rw [OrderedPath.support_reverse] at hi
    exact hpF i (mem_union_right _ hi)
  have hdisj := p.disjoint_for_append q.reverse hjoin hfirst hint
  refine ⟨p.append q.reverse hjoin hdisj, ?_, ?_, ?_⟩
  · simpa [OrderedPath.first_append _ _ _ _ hj] using hpa
  · simpa using hqb
  · apply OrderedPath.append_interior_avoids
    · exact fun i hi => hpF i (mem_union_left _ hi)
    · intro i hi
      have hpos : 0 < i.rev.val := by simp only [Fin.val_rev]; omega
      simpa using hqF i.rev hpos

/-- Turn finite avoidance oracles into a literal copy of the shared constructor. -/
theorem subdivision_of_avoiding_paths {V W : Type*} [Fintype V] [DecidableEq V]
    [DecidableEq W] (B : SimpleGraph V) (c : V → Bool) (k : ℕ) (S : Set V)
    (G : SimpleGraph W) (hc : Turan.ProperBoolColor B c) (hk : 1 ≤ k)
    (apex : Bool → W) (old : V → W)
    (hapex : Function.Injective apex) (hold : Function.Injective old)
    (hdisj : ∀ v b, old v ≠ apex b)
    (hadj : ∀ v ∈ S, G.Adj (apex (c v)) (old v))
    (horacle : ∀ e : Turan.OrientedEdge B c, ∀ F : Finset W,
      F.card ≤ Fintype.card V + 2 + Fintype.card (Turan.OrientedEdge B c) * (k - 1) →
      ∃ p : OrderedPath G k, p.first = old e.val.1 ∧ p.last = old e.val.2 ∧
        ∀ i, p.interior i ∉ F) : Turan.ApexSubdivision B c k S ⊑ G := by
  classical
  let Z := univ.image old ∪ univ.image apex
  have hZ : Z.card ≤ Fintype.card V + 2 := by
    calc
      Z.card ≤ (univ.image old).card + (univ.image apex).card := card_union_le _ _
      _ ≤ (univ : Finset V).card + (univ : Finset Bool).card :=
        Nat.add_le_add card_image_le card_image_le
      _ = Fintype.card V + 2 := by simp
  obtain ⟨f, hf, hfZ, hfinj⟩ := exists_disjoint_path_family G k
    (Fintype.card V + 2 + Fintype.card (Turan.OrientedEdge B c) * (k - 1)) Z
    (fun e : Turan.OrientedEdge B c => old e.val.1) (fun e => old e.val.2)
    (Nat.add_le_add_right hZ _) horacle
  apply SubdivisionModel.isContained (hc := hc) (hk := hk)
  exact {
    apex := apex
    old := old
    path := f
    apex_injective := hapex
    old_injective := hold
    old_ne_apex := hdisj
    path_first := fun e => (hf e).1
    path_last := fun e => (hf e).2
    interior_ne_old := by
      intro e i v hh
      exact hfZ e i (hh ▸ mem_union_left _ (mem_image_of_mem _ (mem_univ v)))
    interior_ne_apex := by
      intro e i b hh
      exact hfZ e i (hh ▸ mem_union_right _ (mem_image_of_mem _ (mem_univ b)))
    interior_injective := hfinj
    apex_adj := hadj }

/-- A nonempty positive-minimum-degree core has a vertex of either host colour. -/
theorem core_has_color {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → Bool) (hc : Turan.ProperBoolColor G c)
    (C : Finset V) (hne : C.Nonempty)
    (hdeg : ∀ v ∈ C, 0 < (C.filter (G.Adj v)).card) (b : Bool) :
    ∃ v ∈ C, c v = b := by
  obtain ⟨v, hv⟩ := hne
  by_cases hcv : c v = b
  · exact ⟨v, hv, hcv⟩
  · obtain ⟨w, hw⟩ := Finset.card_pos.mp (hdeg v hv)
    have hcw := hc (mem_filter.mp hw).2
    refine ⟨w, (mem_filter.mp hw).1, ?_⟩
    cases hv' : c v <;> cases hw' : c w <;> cases b <;> simp_all

/-- A heavy common-neighbour set on one side of a genuine core forces the
universal-apex subdivision.  This is the full finite tree-plus-heavy-path lift,
implemented by sequentially growing fresh arms rather than fixing the tree
in advance.  In particular no divisibility or parity restriction relates `j`
and `j+l`. -/
theorem universalSubdivision_of_heavy_core
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (B : SimpleGraph V) (c : V → Bool) (hc : Turan.ProperBoolColor B c)
    (G : SimpleGraph W) [DecidableRel G.Adj] (color : W → Bool)
    (hcolor : Turan.ProperBoolColor G color) (j l D : ℕ) (hj : 0 < j)
    (P : Finset (OrderedPath G j)) (hP : ProperSegmentBound G P D)
    (L C : Finset W) (w : W) (side : Bool)
    (hL : Fintype.card {v : V // c v = false} ≤ L.card)
    (hwL : w ∉ L) (hwC : w ∉ C) (hLC : Disjoint L C)
    (hwadj : ∀ a ∈ L, G.Adj w a) (hC : C.Nonempty)
    (hdeg : ∀ v ∈ C,
      (Fintype.card V + 2 + Fintype.card (Turan.OrientedEdge B c) * (j + l - 1)) + l +
        Fintype.card V < (C.filter (G.Adj v)).card)
    (hheavy : ∀ a ∈ L, ∀ y ∈ C, color y = side →
      ((Fintype.card V + 2 + Fintype.card (Turan.OrientedEdge B c) * (j + l - 1)) + l + 1) *
        (j - 1) * D ^ 2 < (P.filter (fun p => p.first = a ∧ p.last = y)).card) :
    Turan.UniversalApexSubdivision B c (j + l) ⊑ G := by
  classical
  let H := Fintype.card V + 2 + Fintype.card (Turan.OrientedEdge B c) * (j + l - 1)
  obtain ⟨v, hvC, hvcolor⟩ := core_has_color G color hcolor C hC
    (fun x hx => lt_of_le_of_lt (Nat.zero_le _) (hdeg x hx)) (!(toggleColor l side))
  let N := C.filter (G.Adj v)
  have hN : Fintype.card {b : V // c b = true} ≤ N.card := by
    exact (Fintype.card_subtype_le _).trans (Nat.le_of_lt
      (lt_of_le_of_lt (by omega) (hdeg v hvC)))
  obtain ⟨leftEmb⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card {a : V // c a = false} ≤ Fintype.card L by simpa using hL)
  obtain ⟨rightEmb⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card {b : V // c b = true} ≤ Fintype.card N by simpa using hN)
  let old : V → W := fun x => if h : c x = false then
    (leftEmb ⟨x, h⟩).val else (rightEmb ⟨x, Bool.eq_true_of_not_eq_false h⟩).val
  let apex : Bool → W := fun b => if b = false then w else v
  have holdL (x : V) (hx : c x = false) : old x ∈ L := by
    simp only [old, dif_pos hx]
    exact (leftEmb ⟨x, hx⟩).property
  have holdN (x : V) (hx : c x = true) : old x ∈ N := by
    have hx' : c x ≠ false := by simp [hx]
    simp only [old, dif_neg hx']
    exact (rightEmb ⟨x, Bool.eq_true_of_not_eq_false hx'⟩).property
  have holdC (x : V) (hx : c x = true) : old x ∈ C := (mem_filter.mp (holdN x hx)).1
  have hsep (a : W) (ha : a ∈ L) (b : W) (hb : b ∈ C) : a ≠ b := by
    intro he
    exact (Finset.disjoint_left.mp hLC ha) (he ▸ hb)
  have hold : Function.Injective old := by
    intro x y hxy
    by_cases hx : c x = false <;> by_cases hy : c y = false
    · simp only [old, dif_pos hx, dif_pos hy] at hxy
      have hh := leftEmb.injective (Subtype.ext hxy)
      exact congrArg Subtype.val hh
    · exact False.elim (hsep _ (holdL x hx) _ (holdC y (Bool.eq_true_of_not_eq_false hy)) hxy)
    · exact False.elim (hsep _ (holdL y hy) _ (holdC x (Bool.eq_true_of_not_eq_false hx)) hxy.symm)
    · simp only [old, dif_neg hx, dif_neg hy] at hxy
      have hh := rightEmb.injective (Subtype.ext hxy)
      exact congrArg Subtype.val hh
  have hvw : v ≠ w := fun hh => hwC (hh ▸ hvC)
  have hapex : Function.Injective apex := by
    intro b b' hh
    cases b <;> cases b' <;> simp_all [apex]
  have hdisj : ∀ x b, old x ≠ apex b := by
    intro x b
    by_cases hx : c x = false
    · cases b
      · simpa [apex] using fun (hh : old x = w) => hwL (hh ▸ holdL x hx)
      · simpa [apex] using hsep _ (holdL x hx) _ hvC
    · have hx' := Bool.eq_true_of_not_eq_false hx
      cases b
      · simpa [apex] using fun (hh : old x = w) => hwC (hh ▸ holdC x hx')
      · have hh : G.Adj v (old x) := (mem_filter.mp (holdN x hx')).2
        simpa [apex] using hh.ne.symm
  have hadj : ∀ x ∈ (Set.univ : Set V), G.Adj (apex (c x)) (old x) := by
    intro x _
    cases hx : c x
    · simpa [apex] using hwadj _ (holdL x hx)
    · simpa [apex] using (mem_filter.mp (holdN x hx)).2
  apply subdivision_of_avoiding_paths B c (j + l) Set.univ G hc (by omega)
    apex old hapex hold hdisj hadj
  intro e F hF
  have hea : old e.val.1 ∈ L := holdL _ e.property.2.1
  have heb : old e.val.2 ∈ C := holdC _ e.property.2.2
  have hcb : color (old e.val.2) = toggleColor l side := by
    have hh := hcolor (mem_filter.mp (holdN _ e.property.2.2)).2
    rw [hvcolor] at hh
    cases h₁ : color (old e.val.2) <;> cases h₂ : toggleColor l side <;> simp_all
  apply complete_heavy_path_through_core G color hcolor j l D H hj P hP C F hF side
    (old e.val.1) (old e.val.2) (fun hh => Finset.disjoint_left.mp hLC hea hh) heb hcb
  · intro x hx
    exact lt_of_le_of_lt (Nat.le_add_right _ _) (hdeg x hx)
  · exact hheavy _ hea

end Turan.PathCounting
