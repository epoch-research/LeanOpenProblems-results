import Submission.PathFlip
import Submission.PathMatch

/-! # Insertion at a pivot of a system of simple paths

An unoccupied edge can be inserted into the collection of paths by flipping sides at its
pivot: old spokes are matched to the new near endpoints of the sides, with one free spoke
reserved to extend a previously pivot-avoiding path. -/

namespace EGPath
universe w
variable {I V : Type*} [Fintype I]

private lemma near_ne_pivot {A : Type*} {u : V} {a : A → Bool → List V}
    (h : ∀ i, Simple (hits u a i)) (z : Wing a) : near z ≠ u := by
  rcases z with ⟨⟨i,b⟩,hn⟩
  have hd := List.nodup_append.mp (h i).2
  cases b with
  | false =>
    have hm : (a i false).head hn ∈ (a i false).reverse := List.mem_reverse.mpr (List.head_mem hn)
    exact hd.2.2 _ hm u (.head _)
  | true =>
    intro h'
    have hm := List.head_mem hn
    change (a i true).head hn = u at h'
    rw [h'] at hm
    exact (List.nodup_cons.mp hd.2.1).1 hm

private lemma spokes_of_points {A : Type*} [Fintype A] (u : V) (x : A → V) :
    (Multiset.mapAddMonoidHom (fun z ↦ s(u,z))) (points x) = spokes u x := by
  simp [points,spokes,map_sum,Multiset.mapAddMonoidHom]

private lemma replace_sum {M T : Type*} [AddCommMonoid M] [DecidableEq I]
    (F : T → M) (p : I → T) (j : I) (r : T) :
    (∑ i, F (Function.update p j r i)) + F (p j) = (∑ i, F (p i)) + F r := by
  rw [← Finset.sum_erase_add _ (fun i ↦ F (Function.update p j r i)) (Finset.mem_univ j),
      ← Finset.sum_erase_add _ (fun i ↦ F (p i)) (Finset.mem_univ j), Function.update_self]
  have hEq : (∑ i ∈ (Finset.univ : Finset I).erase j, F (Function.update p j r i)) =
      (∑ i ∈ (Finset.univ : Finset I).erase j, F (p i)) := by
    exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [hEq]; ac_rfl

/-- A one-edge insertion, allowing the pivot itself to have no endpoint occurrence. -/
theorem canInsertAt (I : Type*) (V : Type w) [Fintype I] : CanInsertAt I V := by
  classical
  intro p u v hp hN huv hmiss hpos
  let A := {i : I // u ∈ p i}
  let B := {i : I // u ∉ p i}
  choose l r hl hL using fun i : A ↦ List.eq_append_cons_of_mem i.2
  let a (i : A) (b : Bool) := if b then r i else (l i).reverse
  let b (i : B) := p i.val
  have ha (i : A) : hits u a i = p i.val := by
    simp [hits,a,merge,hl i]
  have hap (i : A) : Simple (hits u a i) := ha i ▸ hp i
  have splitOld {M : Type w} [AddCommMonoid M] (g : List V → M) :
      (∑ i, g (p i)) = (∑ i, g (hits u a i)) + ∑ i, g (b i) := by
    simpa only [ha,b] using (Fintype.sum_subtype_add_sum_subtype (fun i ↦ u ∈ p i)
      (fun i ↦ g (p i))).symm
  have oE : edgeSum p = edgeSum (hits u a) + edgeSum b := splitOld edgeBag
  have oT : endSum p = endSum (hits u a) + endSum b := splitOld endBag
  have hsle : spokes u (@near V A a) ≤ edgeSum p :=
    (spokes_le_hits u a).trans (oE ▸ le_self_add)
  have memnear (t : Wing a) : s(u,near t) ∈ edgeSum p := Multiset.mem_of_le hsle
    (Multiset.mem_sum.mpr ⟨t,Finset.mem_univ _, Multiset.mem_singleton_self _⟩)
  let Free (x : V) := ∃ i : B, x ∈ endBag (b i)
  obtain ⟨f,y,⟨j,hj⟩,hpoints⟩ := choose_flips v Free (spokes_inj _ _ (Multiset.nodup_of_le hsle hN))
    (fun t ht ↦ hmiss (ht ▸ memnear t)) (by
      intro x hx
      have hxu : x ≠ u := by
        rcases hx with rfl | ⟨t,rfl⟩
        · exact huv.symm
        · exact near_ne_pivot hap t
      have hm := hpos x hxu
      rw [oT,Multiset.mem_add] at hm
      rcases hm with hh | hb
      · exact Or.inr (hits_endpoint u a hh hxu)
      · obtain ⟨i,_,hi⟩ := Multiset.mem_sum.mp hb
        exact Or.inl ⟨i,hi⟩)
  obtain ⟨z,hz,hzE,hzT⟩ := can_extend_away (u := u) (hp j.val) j.2 hj
  let h := hits u (flipWing a f)
  let b' := Function.update b j z
  let q (i : I) := if h' : u ∈ p i then h ⟨i,h'⟩ else b' ⟨i,h'⟩
  have hqA (i : A) : q i = h i := dif_pos i.2
  have hqB (i : B) : q i = b' i := dif_neg i.2
  have splitNew {M : Type w} [AddCommMonoid M] (g : List V → M) :
      (∑ i, g (q i)) = (∑ i, g (h i)) + ∑ i, g (b' i) := by
    simpa only [hqA,hqB] using (Fintype.sum_subtype_add_sum_subtype (fun i ↦ u ∈ p i)
      (fun i ↦ g (q i))).symm
  have nE : edgeSum q = edgeSum h + edgeSum b' := splitNew edgeBag
  have nT : endSum q = endSum h + endSum b' := splitNew endBag
  have hfE := hit_flip_edges u a f
  have hfT := hit_flip_ends u a f
  change edgeSum h + _ = _ at hfE
  change endSum h + _ = _ at hfT
  have hsE : spokes u (changed f) + {s(u,y)} = spokes u (@near V A a) + {s(u,v)} := by
    calc
      _ = (Multiset.mapAddMonoidHom (fun z ↦ s(u,z))) (points (changed f) + {y}) := by
        rw [map_add,spokes_of_points]; rfl
      _ = _ := congrArg (Multiset.mapAddMonoidHom (fun z ↦ s(u,z))) hpoints
      _ = _ := by rw [map_add,spokes_of_points]; rfl
  change edgeBag z = {s(u,y)} + edgeBag (b j) at hzE
  change endBag z + {y} = endBag (b j) + {u} at hzT
  have hbE : edgeSum b' + edgeBag (b j) = edgeSum b + edgeBag z := replace_sum edgeBag b j z
  have hbT : endSum b' + endBag (b j) = endSum b + endBag z := replace_sum endBag b j z
  refine ⟨q,?_,?_,?_⟩
  · intro i
    by_cases hi : u ∈ p i
    · exact hqA ⟨i,hi⟩ ▸ hit_flip_simple u a f ⟨i,hi⟩ (hap _)
    · let k : B := ⟨i,hi⟩
      change Simple (q k.val)
      rw [hqB]; change Simple (Function.update b j z k)
      by_cases hh : k = j
      · rwa [hh,Function.update_self]
      · rw [Function.update_of_ne hh]; exact hp i
  · rw [oE,nE]
    ext e
    rw [hzE] at hbE
    have e₁ := congrArg (Multiset.count e) hfE
    have e₂ := congrArg (Multiset.count e) hsE
    have e₃ := congrArg (Multiset.count e) hbE
    simp only [Multiset.count_add] at e₁ e₂ e₃ ⊢; omega
  · rw [oT,nT]
    ext x
    have t₁ := congrArg (Multiset.count x) hfT
    have t₂ := congrArg (Multiset.count x) hpoints
    have t₃ := congrArg (Multiset.count x) hbT
    have t₄ := congrArg (Multiset.count x) hzT
    simp only [Multiset.count_add] at t₁ t₂ t₃ t₄ ⊢; omega

end EGPath
