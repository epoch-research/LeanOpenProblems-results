import Submission.Common

/-! Indexing and coloring the replacement paths of the two-hub lift. -/

namespace E571.Lift

variable (F : Pattern) {k : ℕ}

/-- Position `0` is the old source, position `k` the old destination, and the
other positions are private to this edge. We only use the paths for `0 < k`. -/
def node (e : F.E) (j : Fin (k+1)) : HubV F k :=
  .inr <| if h₀ : j.val = 0 then .inl (F.src e)
    else if h₁ : j.val = k then .inl (F.dst e)
    else .inr (e, ⟨j.val-1, by have := j.isLt; omega⟩)

@[simp] theorem node_zero (e : F.E) : node F e (0 : Fin (k+1)) = .inr (.inl (F.src e)) := by
  simp [node]

@[simp] theorem node_last (hk : 0 < k) (e : F.E) :
    node F e (Fin.last k) = .inr (.inl (F.dst e)) := by
  simp [node, hk.ne']

@[simp] theorem node_inner (e : F.E) (i : Fin (k-1)) :
    node F e (⟨i.val+1, by have := i.isLt; omega⟩ : Fin (k+1)) = .inr (.inr (e,i)) := by
  have h : i.val + 1 ≠ k := by have := i.isLt; omega
  simp [node, h]

/-- This indexing gives precisely the list used by `HubModel`, including for `k = 1`. -/
theorem route_eq_ofFn {V : Type} (hk : 0 < k) (f : HubV F k → V) (e : F.E) :
    route F f e = List.ofFn (fun j : Fin (k+1) ↦ f (node F e j)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [List.ofFn_succ (f := fun j ↦ f (node F e j)),
    List.ofFn_succ_last (f := fun j ↦ f (node F e j.succ))]
  simp only [Fin.succ_last, node_zero, node_last F hk, route, List.cons_append]
  congr 2
  apply congrArg List.ofFn
  funext i
  exact congrArg f (node_inner F e i).symm

/-- Adjacency along the whole route is exactly adjacency on its `Fin k` segments. -/
theorem route_chain_iff {V : Type} (hk : 0 < k) (f : HubV F k → V) (e : F.E)
    (R : V → V → Prop) :
    (route F f e).IsChain R ↔ ∀ i : Fin k, R (f (node F e i.castSucc)) (f (node F e i.succ)) := by
  rw [route_eq_ofFn F hk f e, List.isChain_ofFn]
  exact ⟨fun h i ↦ h i.val (Nat.succ_lt_succ i.isLt), fun h _ hi ↦ h ⟨_, Nat.lt_of_succ_lt_succ hi⟩⟩

/-- All old vertices get spokes; the other edges are the consecutive segments. -/
def src : F.V ⊕ (F.E × Fin k) → HubV F k
  | .inl v => .inl (F.side v)
  | .inr (e,i) => node F e i.castSucc

def dst : F.V ⊕ (F.E × Fin k) → HubV F k
  | .inl v => .inr (.inl v)
  | .inr (e,i) => node F e i.succ

private theorem node_injective (e : F.E) : Function.Injective (node F (k := k) e) := by
  intro i j h
  apply Fin.ext
  have hs : F.src e ≠ F.dst e := fun h ↦ F.opposite e (congrArg F.side h)
  unfold node at h
  simp only [Sum.inr.injEq] at h
  repeat' split at h
  all_goals simp_all only [Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq,
    Fin.mk.injEq, true_and, hs.symm] <;> omega

/-- An interior position identifies its original edge. -/
private theorem edge_of_inner {e e' : F.E} {i : Fin (k+1)} {u : Fin (k-1)}
    (h : node F e i = .inr (.inr (e',u))) : e = e' := by
  by_cases h₀ : i.val = 0 <;> by_cases h₁ : i.val = k <;> simp_all [node]

private theorem segment_edge {e e' : F.E} (i j : Fin k)
    (h : s(node F e i.castSucc, node F e i.succ) = s(node F e' j.castSucc, node F e' j.succ)) :
    e = e' := by
  by_cases hk : k = 1
  · subst k
    have hi : i = 0 := Subsingleton.elim ..
    have hj : j = 0 := Subsingleton.elim ..
    subst i; subst j
    apply F.simple
    simpa [Sym2.eq_iff, node] using h
  -- If k > 1, at least one end of this segment is an interior point.
  have hm : ∃ u : Fin (k-1), node F e i.castSucc = .inr (.inr (e,u)) ∨
      node F e i.succ = .inr (.inr (e,u)) := by
    have := i.isLt
    by_cases hi : i.val = 0
    · refine ⟨⟨0,by omega⟩, Or.inr ?_⟩
      simp [node, hi, Ne.symm hk]
    · refine ⟨⟨i.val-1,by omega⟩, Or.inl ?_⟩
      simp [node, hi, Nat.ne_of_lt i.isLt]
  obtain ⟨u,hm⟩ := hm
  rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases hm with hs | hd
  · exact (edge_of_inner F (h₁.symm.trans hs)).symm
  · exact (edge_of_inner F (h₂.symm.trans hd)).symm
  · exact (edge_of_inner F (h₁.symm.trans hs)).symm
  · exact (edge_of_inner F (h₂.symm.trans hd)).symm

private theorem segment_injective : Function.Injective (fun p : F.E × Fin k ↦
    s(node F p.1 p.2.castSucc, node F p.1 p.2.succ)) := by
  rintro ⟨e,i⟩ ⟨e',j⟩ h
  have he : e = e' := segment_edge F i j h
  subst e'
  apply congrArg (Prod.mk e)
  rcases Sym2.eq_iff.mp h with ⟨h₁,-⟩ | ⟨h₁,h₂⟩
  · exact Fin.castSucc_injective _ (node_injective F e h₁)
  · have h₁' := congrArg Fin.val (node_injective F e h₁)
    have h₂' := congrArg Fin.val (node_injective F e h₂)
    simp only [Fin.val_castSucc, Fin.val_succ] at h₁' h₂'
    omega

theorem simple : Function.Injective (fun e : F.V ⊕ (F.E × Fin k) ↦ s(src F e, dst F e)) := by
  rintro (v|p) (w|q) h
  · simp [src, dst] at h
    exact congrArg Sum.inl h.2
  · rcases q with ⟨e,i⟩
    simp [src, dst, node] at h
  · rcases p with ⟨e,i⟩
    simp [src, dst, node] at h
  · exact congrArg Sum.inr (segment_injective F h)

/-- Alternate `n` times, starting at the given color. -/
private def alt (b : Bool) : ℕ → Bool
  | 0 => b
  | n+1 => !(alt b n)

private theorem alt_not (b : Bool) (n : ℕ) : alt (!b) n = !(alt b n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [alt, ih]

private theorem alt_twice (b : Bool) (n : ℕ) : alt (alt b n) n = b := by
  induction n with
  | zero => rfl
  | succ n ih => simp [alt, alt_not, ih]

/-- The old false side has color false. The old true side is `k` steps from it. -/
private def oldColor (k : ℕ) : Bool → Bool
  | false => false
  | true => alt false k

private theorem oldColor_cross {s t : Bool} (h : s ≠ t) : oldColor k t = alt (oldColor k s) k := by
  cases s <;> cases t <;> simp_all [oldColor, alt_twice]

def side : HubV F k → Bool
  | .inl b => !(oldColor k b)
  | .inr (.inl v) => oldColor k (F.side v)
  | .inr (.inr (e,i)) => alt (oldColor k (F.side (F.src e))) (i.val+1)

private theorem side_node (hk : 0 < k) (e : F.E) (j : Fin (k+1)) :
    side F (node F e j) = alt (oldColor k (F.side (F.src e))) j.val := by
  by_cases h₀ : j.val = 0
  · simp [node, side, h₀, alt]
  by_cases h₁ : j.val = k
  · have hj : j = Fin.last k := Fin.ext h₁
    rw [hj, node_last F hk]
    exact oldColor_cross (F.opposite e)
  have h : j.val - 1 + 1 = j.val := by omega
  simp [node, side, h₀, h₁, h]

theorem opposite (hk : 0 < k) (e : F.V ⊕ (F.E × Fin k)) : side F (src F e) ≠ side F (dst F e) := by
  rcases e with v | ⟨e,i⟩
  · simp [src, dst, side]
  · simp [src, dst, side_node F hk, alt]

end E571.Lift
