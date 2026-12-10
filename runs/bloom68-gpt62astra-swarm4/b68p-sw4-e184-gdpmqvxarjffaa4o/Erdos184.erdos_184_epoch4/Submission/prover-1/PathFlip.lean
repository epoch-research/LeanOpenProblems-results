import Submission.PathModel

/-! # Reorienting the two sides of a path at a pivot -/

namespace EGPath

variable {A V : Type*}

/-- Splitting at the pivot loses no edge, even when one of the sides is empty. -/
private theorem edges_merge (u : V) (p q : List V) :
    edgeBag (merge u p q) = edgeBag (u :: p) + edgeBag (u :: q) := by
  unfold merge
  induction p generalizing u q with
  | nil => simp [edgeBag]
  | cons x p ih =>
    rw [List.reverse_cons, List.append_assoc]
    change edgeBag (p.reverse ++ x :: u :: q) = edgeBag (u :: x :: p) + edgeBag (u :: q)
    rw [ih, edgeBag.eq_1, edgeBag.eq_1, Sym2.eq_swap (a := x) (b := u)]
    ac_rfl

private theorem edges_reverse (p : List V) : edgeBag p.reverse = edgeBag p := by
  cases p with
  | nil => rfl
  | cons x p => simpa [merge, edgeBag, List.reverse_cons] using edges_merge x p []

private theorem edges_cons (u : V) (p : List V) :
    edgeBag (u :: p) = edgeBag p + (headBag p).map (fun x ↦ s(u,x)) := by
  cases p with
  | nil => rfl
  | cons x p => simp [edgeBag, headBag, add_comm]

private theorem ends_merge (u : V) (p q : List V) :
    endBag (merge u p q) = {p.getLastD u} + {q.getLastD u} := by
  simp only [endBag, merge, List.head?_append, List.head?_reverse, List.head?_cons,
    List.getLast?_append, List.getLast?_cons, Option.some_or, List.getLastD_eq_getLast?]
  cases p.getLast? <;> rfl

private theorem ends_reverse (p : List V) : endBag p.reverse = endBag p := by
  simp only [endBag, ← Multiset.coe_add, List.head?_reverse, List.getLast?_reverse, add_comm]

/-- On a nonempty side reversal just exchanges the inner and outer endpoint. On an
empty side the outer endpoint is the pivot and there is no inner endpoint. -/
private theorem side_ends_reverse (u : V) (p : List V) :
    {p.reverse.getLastD u} + headBag p.reverse = {p.getLastD u} + headBag p := by
  by_cases hp : p = []
  · simp [hp]
  · simp [headBag, List.head?_eq_some_head hp, List.getLast?_eq_some_getLast hp, add_comm]

section Local

variable (a : A → Bool → List V)

private theorem flipWing_cases (f : Wing a → Bool) (i : A) (b : Bool) :
    flipWing a f i b = a i b ∨ flipWing a f i b = (a i b).reverse := by
  classical
  by_cases h : a i b = []
  · simp [flipWing, h]
  · cases hf : f ⟨(i,b),h⟩ <;> simp [flipWing, h, flip, hf]

private theorem near_headBag (z : Wing a) : headBag (a z.1.1 z.1.2) = {near z} := by
  simp [headBag, near, List.head?_eq_some_head z.2]

private theorem changed_headBag (f : Wing a → Bool) (z : Wing a) :
    headBag (flipWing a f z.1.1 z.1.2) = {changed f z} := by
  classical
  obtain ⟨⟨i,b⟩,h⟩ := z
  cases hf : f ⟨(i,b),h⟩ <;>
    simp [flipWing, h, flip, hf, changed, near, far, headBag,
      List.head?_eq_some_head h, List.getLast?_eq_some_getLast h]

private theorem extend_front {u x : V} {p : List V} (hp : Simple p) (hu : u ∉ p)
    (hx : p.head? = some x) :
    ∃ q, Simple q ∧ edgeBag q = {s(u,x)} + edgeBag p ∧ endBag q + {x} = endBag p + {u} := by
  obtain ⟨r, rfl⟩ := List.head?_eq_some_iff.mp hx
  refine ⟨u :: x :: r, ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hu, hp.2⟩⟩, rfl, ?_⟩
  simp only [endBag, List.head?_cons, List.getLast?_cons_cons, ← Multiset.coe_add,
    Option.toList_some, Multiset.coe_singleton]
  ac_rfl

end Local

variable [Fintype A] (u : V) (a : A → Bool → List V)

/-- A sum with one term per side, including empty sides. -/
private def sideSum {M : Type*} [AddCommMonoid M] (m : A → Bool → M) : M :=
  ∑ j : A × Bool, m j.1 j.2

private theorem sideSum_pair {M : Type*} [AddCommMonoid M] (m : A → Bool → M) :
    sideSum m = ∑ i, (m i false + m i true) := by
  simp [sideSum, Fintype.sum_prod_type, add_comm]

private theorem sideSum_add {M : Type*} [AddCommMonoid M] (m n : A → Bool → M) :
    sideSum (fun i b ↦ m i b + n i b) = sideSum m + sideSum n := Finset.sum_add_distrib

/-- The head labels of all sides, mapped by `g`. Empty sides have no head label. -/
private def headLabels {W : Type*} (g : V → W) (c : A → Bool → List V) : Multiset W :=
  sideSum (fun i b ↦ (headBag (c i b)).map g)

private theorem headLabels_eq {W : Type*} (g : V → W) (c : A → Bool → List V) (k : Wing a → V)
    (hnil : ∀ i b, a i b = [] → c i b = [])
    (hhead : ∀ z : Wing a, headBag (c z.1.1 z.1.2) = {k z}) :
    headLabels g c = points (fun z ↦ g (k z)) := by
  classical
  let F (j : A × Bool) := (headBag (c j.1 j.2)).map g
  have hz : (∑ j : {j : A × Bool // ¬ a j.1 j.2 ≠ []}, F j.1) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    simp [F, hnil _ _ (not_ne_iff.mp j.2), headBag]
  calc
    headLabels g c = ∑ j : A × Bool, F j := rfl
    _ = (∑ z : Wing a, F z.1) + ∑ j : {j : A × Bool // ¬ a j.1 j.2 ≠ []}, F j.1 :=
      (Fintype.sum_subtype_add_sum_subtype (fun j : A × Bool ↦ a j.1 j.2 ≠ []) F).symm
    _ = _ := by
      rw [hz, add_zero]
      exact Finset.sum_congr rfl fun z _ ↦ by simp [F, hhead z]

private theorem headLabels_near {W : Type*} (g : V → W) :
    headLabels g a = points (fun z : Wing a ↦ g (near z)) :=
  headLabels_eq a g a near (fun _ _ h ↦ h) (near_headBag a)

private theorem headLabels_changed {W : Type*} (f : Wing a → Bool) (g : V → W) :
    headLabels g (flipWing a f) = points (fun z ↦ g (changed f z)) := by
  apply headLabels_eq a g _ (changed f) _ (changed_headBag a f)
  intro i b h
  simp [flipWing, h]

private theorem edgeSum_hits :
    edgeSum (hits u a) = sideSum (fun i b ↦ edgeBag (a i b)) + headLabels (fun x ↦ s(u,x)) a := by
  unfold edgeSum headLabels
  rw [← sideSum_add, sideSum_pair]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [hits, edges_merge, edges_cons]

private theorem endSum_hits : endSum (hits u a) =
    sideSum (fun i b ↦ ({(a i b).getLastD u} : Multiset V)) := by
  simp only [endSum, hits, ends_merge, sideSum_pair]

/-- Every old spoke occurs in the edge multiset of the merged paths, with multiplicity. -/
theorem spokes_le_hits : spokes u (@near _ _ a) ≤ edgeSum (hits u a) := by
  rw [edgeSum_hits, headLabels_near]
  exact le_add_self

/-- Every endpoint other than the pivot is the far end of a nonempty side. -/
theorem hits_endpoint {x : V} (hx : x ∈ endSum (hits u a)) (hxu : x ≠ u) :
    ∃ t : Wing a, far t = x := by
  rw [endSum_hits, sideSum] at hx
  obtain ⟨j, _, hj⟩ := Multiset.mem_sum.mp hx
  have he := Multiset.mem_singleton.mp hj
  have hn : a j.1 j.2 ≠ [] := fun h ↦ hxu (by simpa [h] using he)
  exact ⟨⟨j, hn⟩, by simpa [far, List.getLast?_eq_some_getLast hn] using he.symm⟩

/-- Flipping the sides only permutes the vertices of the merged path. -/
theorem hit_flip_simple {A V : Type*} [Fintype A] (u : V) (a : A → Bool → List V)
    (f : Wing a → Bool) (i : A) (hp : Simple (hits u a i)) :
    Simple (hits u (flipWing a f) i) := by
  have h (b : Bool) : (flipWing a f i b).Perm (a i b) := by
    rcases flipWing_cases a f i b with hb | hb <;> simp [hb]
  have hl : (flipWing a f i false).reverse.Perm (a i false).reverse := by simpa using h false
  exact ⟨by simp [hits, merge], (hl.append ((h true).cons u)).nodup_iff.mpr hp.2⟩

/-- Only the spokes change when sides are flipped. -/
theorem hit_flip_edges (f : Wing a → Bool) :
    edgeSum (hits u (flipWing a f)) + spokes u (@near _ _ a) =
      edgeSum (hits u a) + spokes u (changed f) := by
  have hi : sideSum (fun i b ↦ edgeBag (flipWing a f i b)) =
      sideSum (fun i b ↦ edgeBag (a i b)) := by
    apply Finset.sum_congr rfl
    intro j _
    rcases flipWing_cases a f j.1 j.2 with h | h <;> simp [h, edges_reverse]
  rw [edgeSum_hits, edgeSum_hits, hi, headLabels_changed, headLabels_near]
  change _ + spokes u (changed f) + spokes u (@near _ _ a) =
    _ + spokes u (@near _ _ a) + spokes u (changed f)
  ac_rfl

/-- A flipped side trades its old outer endpoint for its old inner endpoint. -/
theorem hit_flip_ends (f : Wing a → Bool) :
    endSum (hits u (flipWing a f)) + points (changed f) =
      endSum (hits u a) + points (@near _ _ a) := by
  have hc : headLabels id (flipWing a f) = points (changed f) := headLabels_changed a f id
  have hn : headLabels id a = points (@near _ _ a) := headLabels_near a id
  rw [← hc, ← hn]
  simp only [endSum_hits, headLabels, Multiset.map_id, ← sideSum_add]
  apply Finset.sum_congr rfl
  intro j _
  rcases flipWing_cases a f j.1 j.2 with h | h
  · simp only [h]
  · simpa only [h] using side_ends_reverse u (a j.1 j.2)

/-- Extend at the specified endpoint by first orienting the word with that endpoint at its head. -/
theorem can_extend_away {p : List V} {u x : V} (hp : Simple p) (hu : u ∉ p) (hx : x ∈ endBag p) :
    ∃ q, Simple q ∧ edgeBag q = {s(u,x)} + edgeBag p ∧ endBag q + {x} = endBag p + {u} := by
  simp only [endBag, Multiset.mem_coe, List.mem_append, Option.mem_toList] at hx
  rcases hx with h | h
  · exact extend_front hp hu h
  · have hr : Simple p.reverse := ⟨by simpa using hp.1, p.reverse_perm.nodup_iff.mpr hp.2⟩
    simpa only [edges_reverse, ends_reverse] using
      extend_front hr (by simpa using hu : u ∉ p.reverse) (by simpa using h : p.reverse.head? = some x)

end EGPath
