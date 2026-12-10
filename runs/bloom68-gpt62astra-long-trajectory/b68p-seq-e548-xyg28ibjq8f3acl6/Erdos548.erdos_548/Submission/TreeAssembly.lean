import Submission.ArcExtension
import Submission.TreeCut

/-! # Dispersion bound for all finite rooted trees

Split a tree at an edge incident to its root. The side containing the old root
uses one resource list; the other side, together with its attachment edge,
uses a disjoint list. The two face budgets pay for the attachment, while the
disjoint-product inequality pays only the sum of the two pieces' failures.
-/

open Finset SimpleGraph
namespace Erdos548.Lists

variable {U V : Type}

/-- Combine disjoint copies on the two sides of a cut. Only the edge between
`r` and `t` needs a new adjacency check. -/
theorem glue_cut {T : SimpleGraph U} {G : SimpleGraph V} {S : Set U} {r t : U}
    (hr : r ∈ S) (ht : t ∈ Sᶜ)
    (cross : ∀ a b : U, a ∈ S → b ∈ Sᶜ → T.Adj a b → a = r ∧ b = t)
    (f : (T.induce S).Copy G) (g : (T.induce Sᶜ).Copy G)
    (sep : ∀ (a : S) (b : ↥Sᶜ), f a ≠ g b)
    (bridge : G.Adj (f ⟨r, hr⟩) (g ⟨t, ht⟩)) :
    ∃ F : T.Copy G, (∀ a : S, F a = f a) ∧ (∀ b : ↥Sᶜ, F b = g b) := by
  classical
  let m (v : U) := if h : v ∈ S then f ⟨v,h⟩ else g ⟨v,h⟩
  have left (a : S) : m a = f a := dif_pos a.property
  have right (b : ↥Sᶜ) : m b = g b := dif_neg b.property
  have lr {v w : U} (hv : v ∈ S) (hw : w ∈ Sᶜ) (e : T.Adj v w) : G.Adj (m v) (m w) := by
    obtain ⟨rfl, rfl⟩ := cross v w hv hw e
    rw [show m v = _ from left ⟨v,hv⟩, show m w = _ from right ⟨w,hw⟩]
    exact bridge
  refine ⟨⟨⟨m, ?_⟩, ?_⟩, left, right⟩
  · intro v w e
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · rw [show m v = _ from left ⟨v,hv⟩, show m w = _ from left ⟨w,hw⟩]
      exact f.toHom.map_adj (show (T.induce S).Adj ⟨v,hv⟩ ⟨w,hw⟩ from e)
    · exact lr hv hw e
    · exact (lr hw hv e.symm).symm
    · rw [show m v = _ from right ⟨v,hv⟩, show m w = _ from right ⟨w,hw⟩]
      exact g.toHom.map_adj (show (T.induce Sᶜ).Adj ⟨v,hv⟩ ⟨w,hw⟩ from e)
  · intro v w h
    change m v = m w at h
    by_cases hv : v ∈ S <;> by_cases hw : w ∈ S
    · exact congrArg Subtype.val (f.injective ((left ⟨v,hv⟩).symm.trans (h.trans (left ⟨w,hw⟩))))
    · exact (sep ⟨v,hv⟩ ⟨w,hw⟩ ((left ⟨v,hv⟩).symm.trans (h.trans (right ⟨w,hw⟩)))).elim
    · exact (sep ⟨w,hw⟩ ⟨v,hv⟩ ((left ⟨w,hw⟩).symm.trans (h.symm.trans (right ⟨v,hv⟩)))).elim
    · exact congrArg Subtype.val (g.injective ((right ⟨v,hv⟩).symm.trans (h.trans (right ⟨w,hw⟩))))

private theorem rooted_glue [DecidableEq V] {T : SimpleGraph U} {G : SimpleGraph V}
    {S : Set U} {r t : U} (hr : r ∈ S) (ht : t ∈ Sᶜ)
    (cross : ∀ a b : U, a ∈ S → b ∈ Sᶜ → T.Adj a b → a = r ∧ b = t)
    (x : V) (P : Finset V) (hx : x ∉ P) :
    box (rooted (T.induce S) ⟨r,hr⟩ G x) (above G (rooted (T.induce Sᶜ) ⟨t,ht⟩ G) x) P →
    rooted T r G x P := by
  rintro ⟨A, hAP, B, hBP, hd, ⟨f, hfr, hf⟩, w, hw, he, g, hgt, hg⟩
  have hB (b : ↥Sᶜ) : g b ∈ B := by
    by_cases h : b = ⟨t, ht⟩
    · rwa [h, hgt]
    · exact mem_of_mem_erase (hg b h)
  have sep (a : S) (b : ↥Sᶜ) : f a ≠ g b := by
    intro eq
    by_cases h : a = ⟨r, hr⟩
    · rw [h, hfr] at eq
      exact hx (eq ▸ hBP (hB b))
    · exact disjoint_left.mp hd (hf a h) (eq ▸ hB b)
  have bridge : G.Adj (f ⟨r,hr⟩) (g ⟨t,ht⟩) := by rwa [hfr, hgt]
  obtain ⟨F, hl, hrt⟩ := glue_cut hr ht cross f g sep bridge
  refine ⟨F, (hl ⟨r,hr⟩).trans hfr, ?_⟩
  intro v hv
  by_cases hs : v ∈ S
  · rw [show F v = _ from hl ⟨v,hs⟩]
    exact hAP (hf _ (fun eq => hv (congrArg Subtype.val eq)))
  · rw [show F v = _ from hrt ⟨v,hs⟩]
    exact hBP (hB _)

/-- The total failure over ordered host edges for a rooted tree is at most
its number of nonroot vertices times the host order. -/
theorem total_rooted_le [Fintype V] [DecidableEq V] (D : PrefixLaw V) (b : Budgets D)
    (G : SimpleGraph V) [DecidableRel G.Adj] {U : Type} [Fintype U]
    (T : SimpleGraph U) (hT : T.IsTree) (r : U) :
    total D G (rooted T r G) ≤ ((Fintype.card U : ℚ) - 1) * Fintype.card V := by
  classical
  rcases subsingleton_or_nontrivial U with hsub | hnt
  · let : Unique U := ⟨⟨r⟩, fun _ => Subsingleton.elim _ _⟩
    have exists_root (x : V) (P : Finset V) : rooted T r G x P :=
      ⟨⟨⟨fun _ => x, fun {a b} e => (e.ne (Subsingleton.elim a b)).elim⟩,
        fun a b _ => Subsingleton.elim a b⟩, rfl, fun a h => (h (Subsingleton.elim a r)).elim⟩
    have hz (x y : V) : D.d (ground x y) (rooted T r G x) ≤ 0 := by
      rw [← D.all (ground x y)]
      exact D.anti _ _ _ fun P _ _ => exists_root x P
    simpa [total, Fintype.card_unique] using
      (sum_le_sum fun (x : V) (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ G.neighborFinset x) => hz x y)
  obtain ⟨t, ert⟩ := hT.preconnected.exists_adj_of_nontrivial r
  obtain ⟨S, hr, ht, hL, hR, cross⟩ := exists_cut_of_adj hT ert
  let r' : S := ⟨r,hr⟩
  let t' : ↥Sᶜ := ⟨t,ht⟩
  let L := rooted (T.induce S) r' G
  let R := rooted (T.induce Sᶜ) t' G
  have hupL (x) : Up (L x) := up_rooted _ _ _ _
  have hupR (x) : Up (R x) := up_rooted _ _ _ _
  have hpoint (x y : V) : D.d (ground x y) (rooted T r G x) ≤
      D.d (ground x y) (L x) + D.d (ground x y) (above G R x) := by
    apply le_trans (D.anti _ (box (L x) (above G R x)) _ ?_) (b.split _ _ _ (hupL x) (up_above _ _ hupR x))
    intro P hP
    apply rooted_glue hr ht cross
    intro hx
    exact notMem_erase x _ (mem_of_mem_erase (hP hx))
  have hLR : total D G (rooted T r G) ≤ total D G L + total D G (above G R) := by
    unfold total
    rw [← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [← sum_add_distrib]
    exact sum_le_sum fun y _ => hpoint x y
  have il := total_rooted_le D b G (T.induce S) hL r'
  have ir := total_rooted_le D b G (T.induce Sᶜ) hR t'
  have hc : Fintype.card S + Fintype.card ↥Sᶜ = Fintype.card U := by
    rw [Fintype.card_compl_set]
    have hle : Fintype.card S ≤ Fintype.card U :=
      Fintype.card_le_of_injective (Subtype.val : S → U) Subtype.val_injective
    omega
  have hc' : (Fintype.card S : ℚ) + Fintype.card ↥Sᶜ = Fintype.card U := by exact_mod_cast hc
  change total D G L ≤ _ at il
  change total D G R ≤ _ at ir
  linarith only [hLR, il, ir, total_above D b G R hupR, congrArg (· * (Fintype.card V : ℚ)) hc']
termination_by Nat.card U
decreasing_by
  · exact Finite.card_subtype_lt (x := t) ht
  · exact Finite.card_subtype_lt (x := r) (fun h => h hr)

end Erdos548.Lists
