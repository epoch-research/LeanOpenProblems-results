import Submission.Branch15
import Submission.Mass15

/-! Rooted embedding loss for trees and the leaf-extension contradiction. -/
namespace Erdos548.Main15

open SimpleGraph Finset Function
open scoped Classical
variable {V W : Type*}

/-- A rooted copy in which all images other than the root lie in `A`. -/
def Fits (T : SimpleGraph V) (r : V) (G : SimpleGraph W) (u : W) (A : Finset W) : Prop :=
  ∃ f : T.Copy G, f r = u ∧ ∀ t, t ≠ r → f t ∈ A

lemma fits_mono (T : SimpleGraph V) (r : V) (G : SimpleGraph W) (u : W) : Monotone (Fits T r G u) :=
  fun _ _ hab ⟨f, hr, hf⟩ => ⟨f, hr, fun t h => hab (hf t h)⟩

/-- A copy of the other side of a cut, placed wholly inside `A`, with its root adjacent to `u`. -/
def Bud (T : SimpleGraph V) (s : V) (G : SimpleGraph W) (u : W) (A : Finset W) : Prop :=
  ∃ f : T.Copy G, G.Adj u (f s) ∧ ∀ t, f t ∈ A

lemma bud_mono (T : SimpleGraph V) (s : V) (G : SimpleGraph W) (u : W) : Monotone (Bud T s G u) :=
  fun _ _ hab ⟨f, hr, hf⟩ => ⟨f, hr, fun t => hab (hf t)⟩

lemma bud_mass [Fintype W] (T : SimpleGraph V) (r : V) (G : SimpleGraph W) :
    mass G (Bud T r G) ≤ Fintype.card W + mass G (Fits T r G) := by
  classical
  apply mass_unary G (bud_mono T r G)
  rintro u v h S _ ⟨f, hfr, hf⟩
  refine ⟨f, hfr ▸ h, fun t => ?_⟩
  by_cases ht : t = r
  · rw [ht,hfr]; exact mem_insert_self ..
  · exact mem_insert_of_mem <| hf t ht

lemma glue_fits {T : SimpleGraph V} {G : SimpleGraph W} {r s : V} {S : Set V}
    (hr : r ∈ S) (hs : s ∉ S)
    (hcut : ∀ a ∈ S, ∀ b ∉ S, T.Adj a b → a = r ∧ b = s)
    {u : W} {U A : Finset W} (hu : u ∉ U) (ha : A ⊆ U)
    (hL : Fits (T.induce S) ⟨r, hr⟩ G u A)
    (hR : Bud (T.induce Sᶜ) ⟨s, hs⟩ G u (U \ A)) : Fits T r G u U := by
  classical
  obtain ⟨f, fr, hf⟩ := hL
  obtain ⟨g, eg, hg⟩ := hR
  let F (a : V) := if h : a ∈ S then f ⟨a,h⟩ else g ⟨a,h⟩
  have fl (a : S) : F a.val = f a := dif_pos a.prop
  have gr (a : ↥(Sᶜ)) : F a.val = g a := dif_neg a.prop
  have cross (a : S) (b : ↥(Sᶜ)) : f a ≠ g b := by
    intro hab
    obtain ⟨hb1, hb2⟩ := mem_sdiff.mp (hg b)
    by_cases e : a = ⟨r,hr⟩
    · subst a; exact hu (fr ▸ hab.symm ▸ hb1)
    · exact hb2 (hab ▸ hf a e)
  have hfi : Injective F := by
    intro a b hab
    by_cases h : a ∈ S <;> by_cases h' : b ∈ S
    · exact congrArg Subtype.val <| f.injective (by simpa [F,h,h'] using hab)
    · exact False.elim ((cross ⟨a,h⟩ ⟨b,h'⟩) (by simpa [F,h,h'] using hab))
    · exact False.elim ((cross ⟨b,h'⟩ ⟨a,h⟩) (by simpa [F,h,h'] using hab.symm))
    · exact congrArg Subtype.val <| g.injective (by simpa [F,h,h'] using hab)
  have hmap {a b} (e : T.Adj a b) : G.Adj (F a) (F b) := by
    by_cases h : a ∈ S <;> by_cases h' : b ∈ S
    · rw [fl ⟨a,h⟩, fl ⟨b,h'⟩]; exact f.toHom.map_adj (show (T.induce S).Adj _ _ from e)
    · obtain ⟨rfl,rfl⟩ := hcut a h b h' e
      rw [fl ⟨a,h⟩, gr ⟨b,h'⟩, fr]; exact eg
    · obtain ⟨rfl,rfl⟩ := hcut b h' a h e.symm
      rw [gr ⟨a,h⟩, fl ⟨b,h'⟩, fr]; exact eg.symm
    · rw [gr ⟨a,h⟩, gr ⟨b,h'⟩]; exact g.toHom.map_adj (show (T.induce Sᶜ).Adj _ _ from e)
  refine ⟨⟨⟨F, @hmap⟩, hfi⟩, (fl ⟨r,hr⟩).trans fr, ?_⟩
  intro t ht; change F t ∈ U
  by_cases h : t ∈ S
  · rw [fl ⟨t,h⟩]; exact ha (hf _ (fun e => ht (congrArg Subtype.val e)))
  · rw [gr ⟨t,h⟩]; exact (mem_sdiff.mp (hg _)).1

lemma mass_tree {V : Type*} [Fintype V] [Fintype W] (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) (G : SimpleGraph W) : mass G (Fits T r G) ≤ ((Fintype.card V : ℚ)-1)*Fintype.card W := by
  classical
  cases subsingleton_or_nontrivial V with
  | inl hs =>
    have hr (u : W) (S : Finset W) : Fits T r G u S :=
      ⟨⟨⟨fun _ => u, fun {a b} e => (e.ne (hs.elim ..)).elim⟩, fun _ _ _ => hs.elim ..⟩,
        rfl, fun t h => (h (hs.elim ..)).elim⟩
    have he : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨r, fun _ => hs.elim ..⟩
    simp [he, mass_zero G _ hr]
  | inr hn =>
    obtain ⟨s, e⟩ := hT.preconnected.exists_adj_of_nontrivial r
    obtain ⟨S, hr, hs, hL, hR, hcut⟩ := branch_cut hT e
    let rl : S := ⟨r,hr⟩
    let sr : ↥(Sᶜ) := ⟨s,hs⟩
    have hm := mass_glue G (P := Fits (T.induce S) rl G) (Q := Bud (T.induce Sᶜ) sr G)
      (R := Fits T r G) (fun _ _ h _ hsub => glue_fits hr hs hcut h hsub)
    have hbl := mass_tree (T.induce S) hL rl G
    have hbr := mass_tree (T.induce Sᶜ) hR sr G
    have hbu := bud_mass (T.induce Sᶜ) sr G
    have hcards : Fintype.card S + Fintype.card ↥(Sᶜ) = Fintype.card V := by
      simpa using Fintype.card_congr (Equiv.Set.sumCompl S)
    have hcards' : (Fintype.card V : ℚ) = Fintype.card S + Fintype.card ↥(Sᶜ) :=
      by exact_mod_cast hcards.symm
    rw [hcards']; linarith
termination_by Fintype.card V
decreasing_by
  all_goals classical
  all_goals first | exact Fintype.card_subtype_lt hs | exact Fintype.card_subtype_lt (x := r) (show r ∉ Sᶜ from fun h => h hr)

/-- Contraposition at a terminal edge: if no copy of the tree exists, then its
leaf-deleted tree cannot be realized at any dart whose other end is kept free. -/
theorem dense_contains [Fintype V] [Nontrivial V] [Fintype W] (T : SimpleGraph V)
    (hT : T.IsTree) (G : SimpleGraph W)
    (hedge : ((Fintype.card V : ℚ) - 2) * Fintype.card W < 2 * G.edgeSet.ncard) : T.IsContained G := by
  classical
  obtain ⟨l, hl⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p, hp, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hl
  let C : Set V := {l}ᶜ
  let T' := T.induce C
  let r : C := ⟨p,hp.ne.symm⟩
  have ht' : T'.IsTree := ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hl,
    hT.isAcyclic.induce C⟩
  have hb := mass_tree T' ht' r G
  by_contra badcopy
  have hfail : ∀ u v, G.Adj u v → ∀ S ⊆ ground u v, ¬ Fits T' r G u S := by
    rintro u v huv S hsub ⟨f, hfr, hf⟩
    have miss (a : C) : f a ≠ v := by
      by_cases h : a = r
      · rw [h,hfr]; exact huv.ne
      · exact (mem_ground.mp <| hsub <| hf a h).1
    let F (a : V) : W := if h : a = l then v else f ⟨a,h⟩
    have hmap {a b : V} (e : T.Adj a b) : G.Adj (F a) (F b) := by
      by_cases ea : a = l
      · subst a; obtain rfl := huniq b e
        have hfp : F b = u := by simpa [F, e.ne.symm, r] using hfr
        simpa [F, hfp, e.ne.symm] using (show G.Adj v (F b) from hfp ▸ huv.symm)
      by_cases eb : b = l
      · subst b; obtain rfl := huniq a e.symm
        have hfp : F a = u := by simpa [F, e.ne, r] using hfr
        simpa [F, hfp, e.ne] using (show G.Adj (F a) v from hfp ▸ huv)
      · simpa [F, ea, eb] using f.toHom.map_adj (show T'.Adj ⟨a,ea⟩ ⟨b,eb⟩ from e)
    have hi : Injective F := by
      intro a b h
      by_cases ea : a = l <;> by_cases eb : b = l
      · exact ea.trans eb.symm
      · exact False.elim ((miss ⟨b,eb⟩) (by simpa [F,ea,eb] using h.symm))
      · exact False.elim ((miss ⟨a,ea⟩) (by simpa [F,ea,eb] using h))
      · exact congrArg Subtype.val <| f.injective (by simpa [F,ea,eb] using h)
    exact badcopy ⟨⟨⟨F,@hmap⟩,hi⟩⟩
  rw [mass_full G _ hfail] at hb
  have hcard : Fintype.card C + 1 = Fintype.card V := by
    have h := Fintype.card_congr (Equiv.Set.sumCompl ({l} : Set V))
    simpa [C, add_comm] using h
  have hcard' : (Fintype.card V : ℚ) = Fintype.card C + 1 := by exact_mod_cast hcard.symm
  rw [hcard'] at hedge; linarith

end Erdos548.Main15
