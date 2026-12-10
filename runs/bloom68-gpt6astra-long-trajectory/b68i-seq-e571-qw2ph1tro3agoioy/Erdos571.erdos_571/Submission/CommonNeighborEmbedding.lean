import Submission.StationaryTreeFinite
import Submission.RootedGraph

/-!
# Greedy tree embeddings with typed lists and physical avoidance

Lists for distinct roles need not be disjoint. All injectivity and all forbidden
sets in this file concern vertices of the actual host, never role-tagged copies.
The starting list can be prescribed at any chosen root of an ordinary finite tree.
-/

noncomputable section
open scoped Classical

namespace Erdos571.CommonNeighbor
open Finset SimpleGraph StationaryTree

universe u
variable {W : Type u} {V : Type*}

/-- Every vertex in a role list has `h` choices in each adjacent role list. -/
def ListDegrees (T : SimpleGraph W) (G : SimpleGraph V) (D : W → Finset V) (h : ℕ) : Prop :=
  ∀ ⦃u w⦄, T.Adj u w → ∀ x ∈ D u, h ≤ ((D w).filter (G.Adj x)).card

/-- Greedy embedding, with a prescribed starting list and a physical forbidden
set. The proof is by the already proved leaf-growth representation, not by an
assumed tree-embedding theorem. -/
theorem Growth.embed_lists {T : SimpleGraph W} {r : W} (g : Growth T r)
    (G : SimpleGraph V) : ∀ [Fintype W] (D : W → Finset V) (S F : Finset V) (h : ℕ),
      S ⊆ D r → h ≤ S.card → ListDegrees T G D h → F.card + Fintype.card W ≤ h →
      ∃ e : Copy T G, (∀ w, e w ∈ D w) ∧ (∀ w, e w ∉ F) ∧ e r ∈ S := by
  classical
  induction g with
  | @singleton W T r hr =>
    intro _ D S F h hsub hS _ hbudget
    have hcard : Fintype.card W = 1 := by
      let : Unique W := ⟨⟨r⟩, hr⟩
      exact Fintype.card_unique
    obtain ⟨x, hxS, hxF⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show F.card < S.card by omega)
    let e : Copy T G := {
      toHom := { toFun := fun _ => x
                 map_rel' := fun {u w} huw => (huw.ne ((hr u).trans (hr w).symm)).elim }
      injective' := fun u w _ => (hr u).trans (hr w).symm }
    refine ⟨e, ?_, fun _ => hxF, hxS⟩
    intro w
    change x ∈ D w
    rw [hr w]
    exact hsub hxS
  | @leaf W T v p hl r old ih =>
    intro _ D S F h hsub hS hdeg hbudget
    have hc := card_without_add_one v
    obtain ⟨e, heD, heF, heS⟩ := ih (fun w => D w.val) S F h hsub hS
      (fun {_ _} ha x hx => hdeg ha x hx) (by omega)
    let U : Finset V := F ∪ Finset.univ.image (fun w => e w)
    have hU : U.card < h := by
      have hh : U.card ≤ F.card + Fintype.card (Without v) :=
        (Finset.card_union_le _ _).trans (Nat.add_le_add_left
          ((Finset.card_image_le).trans_eq Finset.card_univ) _)
      omega
    let q : Without v := ⟨p, hl.ne.symm⟩
    have hchoices : h ≤ ((D v).filter (G.Adj (e q))).card :=
      hdeg hl.adj.symm (e q) (heD q)
    obtain ⟨x, hx, hxU⟩ := Finset.exists_mem_notMem_of_card_lt_card (hU.trans_le hchoices)
    have hxD := (Finset.mem_filter.mp hx).1
    have hxadj := (Finset.mem_filter.mp hx).2
    have hxF : x ∉ F := fun hh => hxU (Finset.mem_union_left _ hh)
    have hxne (w : Without v) : x ≠ e w := by
      intro he
      apply hxU
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨w, Finset.mem_univ _, he.symm⟩)
    let f : W → V := extend v x e
    have hf_old (w : Without v) : f w.val = e w := extend_other v x e w
    have hf_new : f v = x := extend_at v x e
    have hinj : Function.Injective f := by
      intro a b hab
      by_cases ha : a = v
      · subst a
        by_cases hb : b = v
        · exact hb.symm
        · have he := hf_old ⟨b, hb⟩
          exact (hxne ⟨b, hb⟩ (hf_new.symm.trans (hab.trans he))).elim
      · by_cases hb : b = v
        · subst b
          have he := hf_old ⟨a, ha⟩
          exact (hxne ⟨a, ha⟩ (hf_new.symm.trans (hab.symm.trans he))).elim
        · exact congrArg Subtype.val (e.injective
            ((hf_old ⟨a, ha⟩).symm.trans (hab.trans (hf_old ⟨b, hb⟩))))
    have hhom : ∀ ⦃a b⦄, T.Adj a b → G.Adj (f a) (f b) := by
      intro a b hab
      by_cases ha : a = v
      · subst a
        have hb : b = p := (hl b).mp hab
        subst b
        rw [hf_new, hf_old q]
        exact hxadj.symm
      · by_cases hb : b = v
        · subst b
          have ha' : a = p := (hl a).mp hab.symm
          subst a
          rw [hf_new, hf_old q]
          exact hxadj
        · rw [hf_old ⟨a, ha⟩, hf_old ⟨b, hb⟩]
          exact e.toHom.map_rel hab
    let e' : Copy T G := { toHom := { toFun := f, map_rel' := fun {a b} hab => hhom hab }, injective' := hinj }
    refine ⟨e', ?_, ?_, ?_⟩
    · intro w
      change f w ∈ D w
      by_cases hw : w = v
      · subst w; rwa [hf_new]
      · rw [hf_old ⟨w, hw⟩]; exact heD ⟨w, hw⟩
    · intro w
      change f w ∉ F
      by_cases hw : w = v
      · subst w; rwa [hf_new]
      · rw [hf_old ⟨w, hw⟩]; exact heF ⟨w, hw⟩
    · change f r.val ∈ S
      rw [hf_old r]
      exact heS

/-- The greedy lemma for any ordinary finite tree and any specified root. -/
theorem tree_embed_lists [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) (r : W)
    (G : SimpleGraph V) (D : W → Finset V) (S F : Finset V) (h : ℕ)
    (hsub : S ⊆ D r) (hS : h ≤ S.card) (hdeg : ListDegrees T G D h)
    (hbudget : F.card + Fintype.card W ≤ h) :
    ∃ e : Copy T G, (∀ w, e w ∈ D w) ∧ (∀ w, e w ∉ F) ∧ e r ∈ S := by
  obtain ⟨g⟩ := exists_growth hT r
  exact Growth.embed_lists g G D S F h hsub hS hdeg hbudget

/-- Many copies, simultaneously injective on `Fin t × W`. This enforces
cross-role as well as cross-petal physical disjointness. The same starting
list and the same physical forbidden set are used in every petal. -/
theorem tree_pack_lists [Fintype W] {T : SimpleGraph W} (hT : T.IsTree) (r : W)
    (G : SimpleGraph V) (D : W → Finset V) (S F : Finset V) (h t : ℕ)
    (hsub : S ⊆ D r) (hS : h ≤ S.card) (hdeg : ListDegrees T G D h)
    (hbudget : F.card + t * Fintype.card W ≤ h) :
    ∃ e : Fin t → Copy T G,
      (∀ j w, e j w ∈ D w) ∧ (∀ j w, e j w ∉ F) ∧ (∀ j, e j r ∈ S) ∧
      Function.Injective (fun p : Fin t × W => e p.1 p.2) := by
  classical
  induction t with
  | zero =>
    refine ⟨Fin.elim0, ?_, ?_, ?_, ?_⟩
    · intro j; exact j.elim0
    · intro j; exact j.elim0
    · intro j; exact j.elim0
    · rintro ⟨j, _⟩; exact j.elim0
  | succ t ih =>
    obtain ⟨e, heD, heF, heS, hinj⟩ := ih (by nlinarith)
    let used : Finset V := Finset.univ.image (fun p : Fin t × W => e p.1 p.2)
    have hu : used.card ≤ t * Fintype.card W := by
      simpa [used, Fintype.card_prod] using
        (Finset.card_image_le (s := (Finset.univ : Finset (Fin t × W)))
          (f := fun p => e p.1 p.2))
    have hbudget' : (F ∪ used).card + Fintype.card W ≤ h := by
      have := Finset.card_union_le F used
      nlinarith
    obtain ⟨f, hfD, hfF, hfS⟩ := tree_embed_lists hT r G D S (F ∪ used) h
      hsub hS hdeg hbudget'
    have hfne (w : W) (j : Fin t) (u : W) : f w ≠ e j u := by
      intro he
      apply hfF w
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨(j,u), Finset.mem_univ _, he.symm⟩
    refine ⟨Fin.cons f e, ?_, ?_, ?_, ?_⟩
    · intro j; refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hfD
      · simpa using heD j
    · intro j; refine Fin.cases ?_ (fun j => ?_) j
      · intro w; exact fun hw => hfF w (Finset.mem_union_left _ hw)
      · simpa using heF j
    · intro j; refine Fin.cases ?_ (fun j => ?_) j
      · simpa using hfS
      · simpa using heS j
    · rintro ⟨i, u⟩ ⟨j, w⟩ he
      revert he
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro he
        have huw : u = w := f.injective (by simpa using he)
        subst w; rfl
      · intro he; exact (hfne u j w (by simpa using he)).elim
      · intro he; exact (hfne w i u (by simpa using he.symm)).elim
      · intro he
        have hp : (i,u) = (j,w) := hinj (by simpa using he)
        cases hp; rfl

end Erdos571.CommonNeighbor
