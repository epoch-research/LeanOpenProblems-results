import Submission.EG.CutDefs

/-! # Endpoint stock at a cut -/

namespace EG184
open SimpleGraph Finset
open scoped Classical

variable {V : Type*}

/-- Adding the missing endpoint to each bag of arc endpoints gives the same
bag of visits, including for a track with no arcs. -/
private theorem track_endpoint_balance (t : Track V) :
    t.src ::ₘ (t.arcs : Multiset (V × V)).map Prod.snd =
      t.dst ::ₘ (t.arcs : Multiset (V × V)).map Prod.fst := by
  obtain ⟨a, L⟩ := t
  induction L generalizing a with
  | nil => rfl
  | cons b L ih =>
    change a ::ₘ b ::ₘ ((Track.mk b L).arcs : Multiset (V × V)).map Prod.snd =
      (b :: L).getLastD a ::ₘ a ::ₘ ((Track.mk b L).arcs : Multiset (V × V)).map Prod.fst
    rw [ih b, List.getLastD_cons]
    exact Multiset.cons_swap ..

private theorem run_counts (F : Multiset (Track V)) (v : V) :
    startN F v + ((arcsOf F).map Prod.snd).count v =
      endN F v + ((arcsOf F).map Prod.fst).count v := by
  have h := Multiset.bind_congr (m := F) (fun t _ => track_endpoint_balance t)
  simp only [Multiset.bind_cons, ← Multiset.map_bind] at h
  simpa only [startN, endN, arcsOf, Multiset.count_add] using congrArg (Multiset.count v) h

private noncomputable def flux (A : Multiset (V × V)) (v : V) : ℤ :=
  ((A.map Prod.fst).count v : ℤ) - (A.map Prod.snd).count v

/-- Resolve each endpoint count by the vertex at the other end. -/
private theorem projection_counts [Fintype V] (A : Multiset (V × V)) (v : V) :
    ((A.map Prod.fst).count v = ∑ w : V, A.count (v,w)) ∧
    ((A.map Prod.snd).count v = ∑ w : V, A.count (w,v)) := by
  classical
  induction A using Multiset.induction with
  | empty => simp
  | cons e A ih =>
    obtain ⟨a,b⟩ := e
    simp only [Multiset.map_cons, Multiset.count_cons, Prod.mk.injEq, sum_add_distrib, ih.1, ih.2]
    constructor
    · by_cases h : v = a <;> simp [h]
    · by_cases h : v = b <;> simp [h]

/-- Each neighbor across the cut contributes exactly one outgoing or one
incoming arc, with the sign prescribed by its direction at `v`. -/
private theorem cut_flux [Fintype V] (G : SimpleGraph V) (x : V → ℕ) (d : V → V → Bool)
    (hs : ∀ u v, G.Adj u v → d v u = !(d u v)) (l : ℕ) (v : V) :
    flux (cutArcs G x d l (cell x (l+1) v)).val v = divAt G x d l v := by
  classical
  let A := cutArcs G x d l (cell x (l+1) v)
  have outgoing (w : V) : (v,w) ∈ A ↔ w ∈ group G x l v ∧ d v w = true := by
    simp [A, cutArcs, group, and_assoc, and_comm]
  have incoming (w : V) : (w,v) ∈ A ↔ w ∈ group G x l v ∧ d v w = false := by
    simp only [A, cutArcs, group, mem_filter, mem_univ, true_and, mem_neighborFinset]
    constructor
    · rintro ⟨hadj, hd, ⟨hc, hn⟩, _⟩
      exact ⟨⟨hadj.symm, hc.symm, Ne.symm hn⟩, by simp [hs w v hadj, hd]⟩
    · rintro ⟨⟨hadj, hc, hn⟩, hd⟩
      exact ⟨hadj.symm, by simp [hs v w hadj, hd], ⟨hc.symm, Ne.symm hn⟩, hc.symm⟩
  have multiplicity (e : V × V) : A.val.count e = if e ∈ A then 1 else 0 :=
    Multiset.count_eq_of_nodup A.nodup
  obtain ⟨hf, ht⟩ := projection_counts A.val v
  calc
    flux A.val v = ∑ w : V, ((A.val.count (v,w) : ℤ) - A.val.count (w,v)) := by
      simp only [flux, hf, ht, Nat.cast_sum, sum_sub_distrib]
    _ = ∑ w : V, if w ∈ group G x l v then (if d v w then 1 else -1) else 0 := by
      apply sum_congr rfl
      intro w _
      simp only [multiplicity, outgoing, incoming]
      by_cases h : w ∈ group G x l v <;> cases d v w <;> simp [h]
    _ = divAt G x d l v := Fintype.sum_ite_mem ..

private theorem count_off_cell {T : Type*} (M : Multiset T) (f : T → V)
    {q : V → ℕ} {v : V} {i : ℕ} (hne : q v ≠ i) (h : ∀ t ∈ M, q (f t) = i) :
    (M.map f).count v = 0 := by
  apply Multiset.count_eq_zero_of_notMem
  intro hm
  obtain ⟨t, ht, he⟩ := Multiset.mem_map.mp hm
  exact hne (he ▸ h t ht)

/-- Stock changes are the signed divergence on the corresponding side of the cut. -/
theorem cut_stock {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V → ℕ)
    (d : V → V → Bool) (hs : ∀ u v, G.Adj u v → d v u = !(d u v)) (l : ℕ) (v : V)
    (C : CutOutput V) (hv : C.Valid x l (cell x (l+1) v))
    (ha : asset C = (cutArcs G x d l (cell x (l+1) v)).val) :
    ((endN C.runs v : ℤ) - bStart C v = -(if leftAt x l v then divAt G x d l v else 0)) ∧
    ((startN C.runs v : ℤ) - bEnd C v = (if leftAt x l v then 0 else divAt G x d l v)) := by
  classical
  have balance : ((startN C.runs v : ℤ) - bEnd C v) - ((endN C.runs v : ℤ) - bStart C v) =
      divAt G x d l v := by
    have h₁ := run_counts C.runs v
    have h₂ : flux (asset C) v = divAt G x d l v := by rw [ha]; exact cut_flux G x d hs l v
    simp only [flux, asset, Multiset.map_add, Multiset.count_add, Nat.cast_add] at h₂
    unfold bStart bEnd
    omega
  by_cases hl : leftAt x l v
  · have hn : cell x l v ≠ 2 * cell x (l+1) v + 1 := by unfold leftAt at hl; omega
    have ns : startN C.runs v = 0 :=
      count_off_cell C.runs Track.src (q := cell x l) hn (fun t ht => (hv.2 t ht).2.1)
    have nb : bEnd C v = 0 :=
      count_off_cell C.bridges Prod.snd (q := cell x l) hn (fun e he => (hv.1 e he).2)
    simp [hl, ns, nb] at balance ⊢
    omega
  · have hn : cell x l v ≠ 2 * cell x (l+1) v := by unfold leftAt at hl; omega
    have ne : endN C.runs v = 0 :=
      count_off_cell C.runs Track.dst (q := cell x l) hn (fun t ht => (hv.2 t ht).2.2.1)
    have nb : bStart C v = 0 :=
      count_off_cell C.bridges Prod.fst (q := cell x l) hn (fun e he => (hv.1 e he).1)
    simpa [hl, ne, nb] using balance

end EG184
