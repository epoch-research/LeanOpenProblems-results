import Submission.Apex.TransferInterfaces

/-! Position-indexed paths and the finite avoidance argument for shrub assembly. -/

namespace Apex.ShrubAssemblyAux

open Finset Function SimpleGraph Erdos571Rooted
open scoped BigOperators Classical

noncomputable section

set_option autoImplicit false

variable {W : Type*} {G : SimpleGraph W} {d : ℕ}

/-- A simple path with its positions numbered from zero. -/
structure Segment (G : SimpleGraph W) (d : ℕ) where
  vertex : Fin (d+1) ↪ W
  step : ∀ i : Fin d, G.Adj (vertex i.castSucc) (vertex i.succ)

namespace Segment

/-- Convert the tail representation used by the heavy-link oracle. -/
def ofTail {x : W} {p : List W} (h : PathFrom G x d p) : Segment G d where
  vertex := ⟨fun i ↦ (x :: p).get (i.cast (by simp [h.length_eq])), fun i j e ↦
    Fin.ext (congrArg (fun t : Fin (x :: p).length ↦ t.val)
      (List.nodup_iff_injective_get.mp h.nodup e))⟩
  step i := List.isChain_iff_getElem.mp h.chain i.val
    (by simpa only [List.length_cons, h.length_eq, Fin.val_succ] using i.succ.isLt)

@[simp] theorem ofTail_zero {x : W} {p : List W} (h : PathFrom G x d p) :
    (ofTail h).vertex 0 = x := rfl

@[simp] theorem ofTail_last {x : W} {p : List W} (h : PathFrom G x d p) :
    (ofTail h).vertex (Fin.last d) = p.getLastD x := by
  have hn : x :: p ≠ [] := List.cons_ne_nil _ _
  rw [← List.getLastD_cons (a := x), List.getLastD_eq_getLast?,
    List.getLast?_eq_some_getLast hn, Option.getD_some, List.getLast_eq_getElem hn]
  have hl : (x :: p).length - 1 = d := by simp [h.length_eq]
  exact congrArg (x :: p).get (Fin.ext hl.symm)

/-- Reversal uses symmetry of host adjacency and preserves simplicity. -/
def reverse (P : Segment G d) : Segment G d where
  vertex := ⟨fun i ↦ P.vertex i.rev, P.vertex.injective.comp Fin.rev_injective⟩
  step i := by
    change G.Adj (P.vertex i.castSucc.rev) (P.vertex i.succ.rev)
    rw [Fin.rev_castSucc, Fin.rev_succ]
    exact (P.step i.rev).symm

@[simp] theorem reverse_zero (P : Segment G d) : P.reverse.vertex 0 = P.vertex (Fin.last d) := by
  change P.vertex (Fin.rev 0) = _
  rw [Fin.rev_zero]

@[simp] theorem reverse_last (P : Segment G d) : P.reverse.vertex (Fin.last d) = P.vertex 0 := by
  change P.vertex (Fin.last d).rev = _
  rw [Fin.rev_last]

/-- Only strict internal positions are reserved by a lift. -/
def inside (P : Segment G d) : Finset W :=
  (univ.filter (fun i : Fin (d+1) ↦ 0 < i.val ∧ i.val < d)).map P.vertex

theorem mem_inside (P : Segment G d) {i : Fin (d+1)} (h₀ : 0 < i.val) (hd : i.val < d) :
    P.vertex i ∈ P.inside := by
  exact mem_map.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, h₀, hd⟩, rfl⟩

theorem card_inside_le (P : Segment G d) : P.inside.card ≤ d+1 := by
  simpa [inside] using (card_filter_le (univ : Finset (Fin (d+1)))
    (fun i ↦ 0 < i.val ∧ i.val < d))

theorem inside_ofTail_subset {x : W} {p : List W} (h : PathFrom G x d p) :
    (ofTail h).inside ⊆ CriticalFamily.interior p := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
  obtain ⟨_, hi₀, hid⟩ := mem_filter.mp hi
  have hi' : i.val - 1 < p.dropLast.length := by
    rw [List.length_dropLast, h.length_eq]
    omega
  apply List.mem_toFinset.mpr
  have he : i.val - 1 + 1 = i.val := by omega
  convert List.getElem_mem hi' using 1
  have hb : i.val - 1 + 1 < (x :: p).length := by simpa only [he, List.length_cons, h.length_eq] using i.isLt
  rw [List.getElem_dropLast, ← List.getElem_cons_succ x p (i.val - 1) hb]
  exact congrArg (x :: p).get (Fin.ext (by exact he.symm))

theorem inside_reverse_subset (P : Segment G d) : P.reverse.inside ⊆ P.inside := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hv
  obtain ⟨_, h₀, hd⟩ := mem_filter.mp hi
  apply P.mem_inside <;> simp only [Fin.val_rev] <;> omega

end Segment

/-- Lift a directed relation pair, with either orientation of the resulting path. -/
theorem exists_segment {x y : W} {Z : Finset W} (b : Bool)
    (h : ∃ p : List W, PathFrom G x d p ∧ p.getLastD x = y ∧
      Disjoint (CriticalFamily.interior p) Z) :
    ∃ P : Segment G d, P.vertex 0 = (if b then y else x) ∧
      P.vertex (Fin.last d) = (if b then x else y) ∧ Disjoint P.inside Z := by
  obtain ⟨p, hp, hlast, hZ⟩ := h
  let P := Segment.ofTail hp
  have hP : Disjoint P.inside Z := hZ.mono_left (Segment.inside_ofTail_subset hp)
  cases b
  · exact ⟨P, Segment.ofTail_zero hp, (Segment.ofTail_last hp).trans hlast, hP⟩
  · exact ⟨P.reverse, (P.reverse_zero.trans (Segment.ofTail_last hp)).trans hlast,
      P.reverse_last.trans (Segment.ofTail_zero hp), hP.mono_left P.inside_reverse_subset⟩

/-- Greedy packing in a finite labelled family. The bound reserves the fixed set
and allows at most `m` new forbidden vertices per label. -/
theorem choose_avoiding {I C : Type*} [Fintype I] (Z : Finset W) (U : C → Finset W)
    (ok : I → C → Prop) (m : ℕ) (hsize : ∀ c, (U c).card ≤ m)
    (hsupply : ∀ (i : I) (B : Finset W), B.card ≤ Z.card + Fintype.card I * m →
      ∃ c, ok i c ∧ Disjoint (U c) B) :
    ∃ f : I → C, (∀ i, ok i (f i)) ∧ (∀ i, Disjoint (U (f i)) Z) ∧
      Pairwise fun i j ↦ Disjoint (U (f i)) (U (f j)) := by
  have aux (s : Finset I) : ∃ f : ∀ i ∈ s, C,
      (∀ i hi, ok i (f i hi)) ∧ (∀ i hi, Disjoint (U (f i hi)) Z) ∧
      (∀ i j hi hj, i ≠ j → Disjoint (U (f i hi)) (U (f j hj))) := by
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨fun _ hi ↦ (notMem_empty _ hi).elim, fun _ hi ↦ (notMem_empty _ hi).elim,
        fun _ hi ↦ (notMem_empty _ hi).elim, fun _ _ hi ↦ (notMem_empty _ hi).elim⟩
    | @insert a s ha ih =>
      obtain ⟨f, hok, hZ, hd⟩ := ih
      let B := s.attach.biUnion (fun i ↦ U (f i.val i.property))
      have hB : B.card ≤ Fintype.card I * m := calc
        _ ≤ ∑ i ∈ s.attach, (U (f i.val i.property)).card := card_biUnion_le
        _ ≤ ∑ _i ∈ s.attach, m := sum_le_sum fun i _ ↦ hsize (f i.val i.property)
        _ = s.card * m := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ (card_le_univ _)
      obtain ⟨c, hc, hcd⟩ := hsupply a (Z ∪ B)
        ((card_union_le _ _).trans (Nat.add_le_add_left hB _))
      rw [disjoint_union_right] at hcd
      have hsep (i : I) (hi : i ∈ s) : Disjoint (U c) (U (f i hi)) :=
        hcd.2.mono_right (subset_biUnion_of_mem (fun j ↦ U (f j.val j.property)) (mem_attach s ⟨i,hi⟩))
      let g (i : I) (hi : i ∈ insert a s) : C :=
        if e : i = a then c else f i ((mem_insert.mp hi).resolve_left e)
      have ga (hi : a ∈ insert a s) : g a hi = c := by simp [g]
      have gs (i : I) (hi : i ∈ s) (hi' : i ∈ insert a s) : g i hi' = f i hi := by
        have hn : i ≠ a := fun e ↦ ha (e ▸ hi)
        simp [g, hn]
      refine ⟨g, ?_, ?_, ?_⟩
      · intro i hi
        rcases mem_insert.mp hi with rfl | hs
        · rw [ga hi]; exact hc
        · rw [gs _ hs hi]; exact hok _ hs
      · intro i hi
        rcases mem_insert.mp hi with rfl | hs
        · rw [ga hi]; exact hcd.1
        · rw [gs _ hs hi]; exact hZ _ hs
      · intro i j hi hj hij
        rcases mem_insert.mp hi with rfl | hsi <;> rcases mem_insert.mp hj with rfl | hsj
        · exact (hij rfl).elim
        · rw [ga hi, gs _ hsj hj]; exact hsep _ hsj
        · rw [gs _ hsi hi, ga hj]; exact (hsep _ hsi).symm
        · rw [gs _ hsi hi, gs _ hsj hj]; exact hd _ _ hsi hsj hij
  obtain ⟨f, hf, hZ, hd⟩ := aux univ
  exact ⟨fun i ↦ f i (mem_univ _), fun i ↦ hf i _, fun i ↦ hZ i _, fun {_ _} h ↦ hd _ _ _ _ h⟩

/-- The fixed vertex labels: originals, apices, positive positions on the B
legs, and private junction slots (there is also an unused slot at knot zero). -/
abbrev Mark (V E : Type*) (q r : ℕ) := V ⊕ (Bool ⊕ ((E × Fin r) ⊕ (E × Fin q)))

variable {V : Type*} [Fintype V] {F : SimpleGraph V} {χ : ProperColoring F} {q r : ℕ}

/-- The part of the placement that is fixed before any heavy links are lifted. -/
structure Frame (F : SimpleGraph V) (χ : ProperColoring F) (q r : ℕ) (G : SimpleGraph W) where
  mark : Mark V (BalanceOldEdge F χ) q r ↪ W
  reserved : Finset W
  mark_mem : ∀ a, mark a ∈ reserved
  short : ∀ v, G.Adj (mark (.inl v)) (mark (.inr (.inl (χ.val v))))
  leg : BalanceOldEdge F χ → Segment G r
  leg_start : ∀ e, (leg e).vertex 0 = mark (.inl e.val.2)
  leg_succ : ∀ e (i : Fin r), (leg e).vertex i.succ = mark (.inr (.inr (.inl (e,i))))

namespace Frame

variable (T : Frame F χ q r G)

/-- Knots are counted from the B leaf, with the A original last. -/
def knot (e : BalanceOldEdge F χ) (i : Fin (q+1)) : W :=
  if i.val = 0 then (T.leg e).vertex (Fin.last r)
  else if hi : i.val < q then T.mark (.inr (.inr (.inr (e, ⟨i.val,hi⟩))))
  else T.mark (.inl e.val.1)

@[simp] theorem knot_zero (e : BalanceOldEdge F χ) :
    T.knot e 0 = (T.leg e).vertex (Fin.last r) := by simp [knot]

theorem knot_last (hq : 0 < q) (e : BalanceOldEdge F χ) :
    T.knot e (Fin.last q) = T.mark (.inl e.val.1) := by simp [knot, Nat.ne_of_gt hq]

theorem knot_middle (e : BalanceOldEdge F χ) (i : Fin q) (hi : 0 < i.val) :
    T.knot e i.castSucc = T.mark (.inr (.inr (.inr (e,i)))) := by
  simp [knot, Nat.ne_of_gt hi, i.isLt]

end Frame

/-- Simultaneously lifted links, with interiors disjoint from the entire fixed
placement and from each other. -/
structure Links (T : Frame F χ q r G) (d : ℕ) where
  path : (BalanceOldEdge F χ × Fin q) → Segment G d
  start : ∀ a, (path a).vertex 0 = T.knot a.1 a.2.castSucc
  finish : ∀ a, (path a).vertex (Fin.last d) = T.knot a.1 a.2.succ
  avoids : ∀ a, Disjoint (path a).inside T.reserved
  disjoint : Pairwise fun a b ↦ Disjoint (path a).inside (path b).inside

theorem Frame.lift (T : Frame F χ q r G)
    (hsupply : ∀ (a : BalanceOldEdge F χ × Fin q) (Z : Finset W),
      Z.card ≤ T.reserved.card + Fintype.card (BalanceOldEdge F χ × Fin q) * (d+1) →
      ∃ P : Segment G d, P.vertex 0 = T.knot a.1 a.2.castSucc ∧
        P.vertex (Fin.last d) = T.knot a.1 a.2.succ ∧ Disjoint P.inside Z) :
    Nonempty (Links T d) := by
  let ok (a : BalanceOldEdge F χ × Fin q) (P : Segment G d) :=
    P.vertex 0 = T.knot a.1 a.2.castSucc ∧ P.vertex (Fin.last d) = T.knot a.1 a.2.succ
  obtain ⟨f, hok, hZ, hd⟩ := choose_avoiding T.reserved Segment.inside ok (d+1)
    Segment.card_inside_le (fun a Z hZ ↦ by
      obtain ⟨P, h₁, h₂, h₃⟩ := hsupply a Z hZ
      exact ⟨P, ⟨h₁,h₂⟩, h₃⟩)
  exact ⟨⟨f, fun a ↦ (hok a).1, fun a ↦ (hok a).2, hZ, hd⟩⟩

end

end Apex.ShrubAssemblyAux
