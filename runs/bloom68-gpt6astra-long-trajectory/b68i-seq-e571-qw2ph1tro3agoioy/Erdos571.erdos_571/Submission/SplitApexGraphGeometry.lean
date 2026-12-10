import Submission.SplitApexGraphModel

/-!
# Paths, proper colors, connectivity, and the rooted split operation

`split σ n` means `E^split_(n+1)`. The old root `r` is retained as
`Sum.inl (Sum.inl r)`; it is not duplicated or replaced by a private root.
`envelope σ n` is the ordinary construction arming every OLD vertex.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Erdos571.SplitApex
open SimpleGraph Finset RootedGraph AlgebraicLower.Union

variable {V M R U : Type*} {F : SimpleGraph V}

/-- Literal consecutive adjacency on each old-edge path. -/
theorem armed_step_adj (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ)
    (e : OEdge F σ) (i : Fin (n+1)) :
    (armed σ move n).Adj (.inr (point σ n e i.castSucc))
      (.inr (point σ n e i.succ)) :=
  (armed_adj_iff σ move n _ _).mpr ⟨.inl (e,i),rfl⟩

/-- Every old edge is replaced by an actual injective `(n+1)`-edge path. -/
def pathCopy (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ) (e : OEdge F σ) :
    Copy (pathGraph (n+2)) (armed σ move n) where
  toHom := {
    toFun := fun i => .inr (point σ n e i)
    map_rel' := by
      intro i j h
      have step (i j : Fin (n+2)) (h : i.val+1 = j.val) :
          (armed σ move n).Adj (.inr (point σ n e i)) (.inr (point σ n e j)) := by
        let k : Fin (n+1) := ⟨i.val,by have := j.isLt; omega⟩
        have hi : k.castSucc = i := Fin.ext rfl
        have hj : k.succ = j := Fin.ext h
        simpa only [hi,hj] using armed_step_adj σ move n e k
      rcases pathGraph_adj.mp h with h | h
      · exact step i j h
      · exact (step j i h).symm }
  injective' := fun _ _ h => point_injective σ n e (Sum.inr_injective h)

@[simp] theorem pathCopy_apply (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ)
    (e : OEdge F σ) (i : Fin (n+2)) :
    pathCopy σ move n e i = .inr (point σ n e i) := rfl

@[simp] theorem arm_adj (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ) (m : M) :
    (armed σ move n).Adj (.inl (apex σ move m)) (.inr (.inl (move m))) :=
  (armed_adj_iff σ move n _ _).mpr ⟨.inr m,rfl⟩

/-- Exact arm neighborhood: no middle, apex, or unarmed old vertex is attached. -/
theorem armed_apex_adj_iff (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ)
    (b : Used σ move) (x : ArmedVertex σ move n) :
    (armed σ move n).Adj (.inl b) x ↔
      ∃ m : M, x = .inr (.inl (move m)) ∧ σ (move m) = b.val := by
  constructor
  · intro h
    obtain ⟨i,hi⟩ := (armed_adj_iff σ move n _ _).mp h
    cases i with
    | inl z =>
      change s(Sum.inr (point σ n z.1 z.2.castSucc),
        Sum.inr (point σ n z.1 z.2.succ)) = s(Sum.inl b,x) at hi
      rcases Sym2.eq_iff.mp hi with ⟨h₁,_⟩ | ⟨_,h₂⟩
      · cases h₁
      · cases h₂
    | inr m =>
      rcases Sym2.eq_iff.mp hi with ⟨h₁,h₂⟩ | ⟨_,h₂⟩
      · exact ⟨m,h₂.symm,congrArg Subtype.val (Sum.inl_injective h₁)⟩
      · cases h₂
  · rintro ⟨m,rfl,hm⟩
    have hb : apex σ move m = b := Subtype.ext hm
    simpa only [hb] using arm_adj σ move n m

/-- Each moving vertex has exactly the arm indexed by its OLD color. -/
theorem armed_apex_adj_moving_iff (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ)
    (b : Used σ move) (m : M) :
    (armed σ move n).Adj (.inl b) (.inr (.inl (move m))) ↔ σ (move m) = b.val := by
  rw [armed_apex_adj_iff]
  constructor
  · rintro ⟨k,hk,hc⟩
    have hkm : m = k := move.injective (Sum.inl_injective (Sum.inr_injective hk))
    simpa only [hkm] using hc
  · intro h
    exact ⟨m,rfl,h⟩

/-- Old adjacent vertices remain connected, not necessarily adjacent. -/
theorem old_adj_reachable (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ)
    {v w : V} (h : F.Adj v w) :
    (armed σ move n).Reachable (.inr (.inl v)) (.inr (.inl w)) := by
  obtain ⟨e,he⟩ := OEdge.toEdge_surjective σ ⟨s(v,w),h⟩
  have he' := congrArg Subtype.val he
  change s(OEdge.left σ e,OEdge.right σ e) = s(v,w) at he'
  have hp := ((pathGraph_connected (n+1)) 0 (Fin.last (n+1))).map
    (pathCopy σ move n e).toHom
  change (armed σ move n).Reachable (.inr (point σ n e 0))
    (.inr (point σ n e (Fin.last (n+1)))) at hp
  simp only [point_zero,point_last] at hp
  rcases Sym2.eq_iff.mp he' with ⟨hv,hw⟩ | ⟨hw,hv⟩
  · simpa only [hv,hw] using hp
  · simpa only [hv,hw] using hp.symm

theorem old_reachable (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ)
    {v w : V} (h : F.Reachable v w) :
    (armed σ move n).Reachable (.inr (.inl v)) (.inr (.inl w)) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.rfl
  | cons h p ih => exact (old_adj_reachable σ move n h).trans ih

/-- No connectedness or acyclicity of the moving set is required. -/
theorem armed_connected (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ)
    (hF : F.Connected) : (armed σ move n).Connected := by
  let : Nonempty (ArmedVertex σ move n) := ⟨.inr (.inl (Classical.choice hF.nonempty))⟩
  have hv (x : ArmedVertex σ move n) :
      ∃ v : V, (armed σ move n).Reachable x (.inr (.inl v)) := by
    rcases x with b | v | ⟨e,i⟩
    · obtain ⟨m,hm⟩ := b.property
      have hb : apex σ move m = b := Subtype.ext hm
      exact ⟨move m,by simpa only [hb] using (arm_adj σ move n m).reachable⟩
    · exact ⟨v,Reachable.rfl⟩
    · refine ⟨OEdge.left σ e,?_⟩
      have hp := ((pathGraph_connected (n+1)) ⟨i.val+1,by omega⟩ 0).map
        (pathCopy σ move n e).toHom
      change (armed σ move n).Reachable (.inr (point σ n e ⟨i.val+1,by omega⟩))
        (.inr (point σ n e 0)) at hp
      simpa only [point_middle,point_zero] using hp
  refine ⟨?_⟩
  intro x y
  obtain ⟨v,hx⟩ := hv x
  obtain ⟨w,hy⟩ := hv y
  exact hx.trans ((old_reachable σ move n (hF v w)).trans hy.symm)

def parity (k : ℕ) : Bool := decide (k % 2 = 1)

def oldColor (n : ℕ) (b : Bool) : Bool := if n % 2 = 0 then b else false

@[simp] theorem oldColor_false (n : ℕ) : oldColor n false = false := by simp [oldColor]

@[simp] theorem oldColor_true (n : ℕ) : oldColor n true = parity (n+1) := by
  have := Nat.mod_lt n (by omega : 0 < 2)
  by_cases h : n % 2 = 0
  · have h' : (n+1)%2 = 1 := by omega
    simp [oldColor,parity,h,h']
  · have h' : (n+1)%2 ≠ 1 := by omega
    simp [oldColor,parity,h,h']

theorem parity_succ_ne (k : ℕ) : parity k ≠ parity (k+1) := by
  have := Nat.mod_lt k (by omega : 0 < 2)
  by_cases h : k % 2 = 1
  · have h' : (k+1)%2 ≠ 1 := by omega
    simp [parity,h,h']
  · have h' : (k+1)%2 = 1 := by omega
    simp [parity,h,h']

def subColor (σ : F.Coloring Bool) (n : ℕ) : SubVertex F σ n → Bool
  | .inl v => oldColor n (σ v)
  | .inr (_,i) => parity (i.val+1)

@[simp] theorem point_color (σ : F.Coloring Bool) (n : ℕ) (e : OEdge F σ)
    (i : Fin (n+2)) : subColor σ n (point σ n e i) = parity i.val := by
  unfold point
  split_ifs with h₀ h₁
  · simp [subColor,h₀,parity]
  · simp [subColor,h₁]
  · change parity (i.val-1+1) = parity i.val
    congr 1
    omega

def armedColorFn (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ) :
    ArmedVertex σ move n → Bool
  | .inl b => !(oldColor n b.val)
  | .inr v => subColor σ n v

/-- Proper for odd AND even path lengths; apex identities do not change. -/
def armedColor (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ) :
    (armed σ move n).Coloring Bool where
  toFun := armedColorFn σ move n
  map_rel' := by
    intro x y h
    obtain ⟨i,hi⟩ := (armed_adj_iff σ move n x y).mp h
    cases i with
    | inl z =>
      change s(Sum.inr (point σ n z.1 z.2.castSucc),
        Sum.inr (point σ n z.1 z.2.succ)) = s(x,y) at hi
      have hc : armedColorFn σ move n (.inr (point σ n z.1 z.2.castSucc)) ≠
          armedColorFn σ move n (.inr (point σ n z.1 z.2.succ)) := by
        simpa only [armedColorFn,point_color,Fin.val_castSucc,Fin.val_succ] using
          parity_succ_ne z.2.val
      rcases Sym2.eq_iff.mp hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hc
      · exact hc.symm
    | inr m =>
      have hc : armedColorFn σ move n (.inl (apex σ move m)) ≠
          armedColorFn σ move n (.inr (.inl (move m))) := by
        change (!(oldColor n (σ (move m)))) ≠ oldColor n (σ (move m))
        cases oldColor n (σ (move m)) <;> decide
      rcases Sym2.eq_iff.mp hi with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hc
      · exact hc.symm

theorem armed_bipartite (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ) :
    (armed σ move n).IsBipartite := by simpa using (armedColor σ move n).colorable

theorem pathEdge_old_pair (σ : F.Coloring Bool) (n : ℕ)
    (z : OEdge F σ × Fin (n+1)) (v w : V)
    (h : pathEdge σ n z = s(.inl v,.inl w)) : n = 0 ∧ F.Adj v w := by
  have hn : n = 0 := by
    by_contra hn
    obtain ⟨k,hk⟩ := pathEdge_has_middle σ (Nat.pos_of_ne_zero hn) z
    rw [h] at hk
    simp at hk
  subst n
  have hz : z.2 = 0 := by apply Fin.ext; have := z.2.isLt; omega
  simp only [pathEdge,hz,point,Fin.val_castSucc,Fin.val_zero,↓reduceDIte,
    Fin.val_succ,Nat.zero_add,Nat.one_ne_zero] at h
  have h' : s(OEdge.left σ z.1,OEdge.right σ z.1) = s(v,w) :=
    Sym2.map.injective Sum.inl_injective h
  refine ⟨rfl,?_⟩
  rcases Sym2.eq_iff.mp h' with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simpa only [h₁,h₂] using OEdge.adjacent σ z.1
  · simpa only [h₁,h₂] using (OEdge.adjacent σ z.1).symm

section Rooted
variable {F : SimpleGraph (R ⊕ U)}

/-- Only old nonroots are armed by the rooted operation. -/
def moving : U ↪ R ⊕ U := ⟨Sum.inr,Sum.inr_injective⟩
abbrev NewRoot (σ : F.Coloring Bool) := Used σ (moving (R := R) (U := U))
abbrev Roots (σ : F.Coloring Bool) := R ⊕ NewRoot σ
abbrev Nonroots (σ : F.Coloring Bool) (n : ℕ) := U ⊕ (OEdge F σ × Fin n)

/-- Merely reorder vertices to expose the independent-root interface. -/
def reorder (σ : F.Coloring Bool) (n : ℕ) :
    (Roots σ ⊕ Nonroots σ n) ≃ ArmedVertex σ moving n where
  toFun
    | .inl (.inl r) => .inr (.inl (.inl r))
    | .inl (.inr b) => .inl b
    | .inr (.inl u) => .inr (.inl (.inr u))
    | .inr (.inr z) => .inr (.inr z)
  invFun
    | .inl b => .inl (.inr b)
    | .inr (.inl (.inl r)) => .inl (.inl r)
    | .inr (.inl (.inr u)) => .inr (.inl u)
    | .inr (.inr z) => .inr (.inr z)
  left_inv := by rintro ((r | b) | (u | z)) <;> rfl
  right_inv := by rintro (b | ((r | u) | z)) <;> rfl

/-- The actual rooted split operation of length `n+1`. -/
def split (σ : F.Coloring Bool) (n : ℕ) : SimpleGraph (Roots σ ⊕ Nonroots σ n) :=
  (armed σ moving n).comap (reorder σ n)

def splitIso (σ : F.Coloring Bool) (n : ℕ) : split σ n ≃g armed σ moving n :=
  Iso.comap (reorder σ n) _

/-- The original root is literally retained, with the same value `r`. -/
def oldRoot (σ : F.Coloring Bool) (n : ℕ) (r : R) : Roots σ ⊕ Nonroots σ n :=
  .inl (.inl r)

def splitColor (σ : F.Coloring Bool) (n : ℕ) : (split σ n).Coloring Bool :=
  (armedColor σ moving n).comap (splitIso σ n).toHom

theorem split_bipartite (σ : F.Coloring Bool) (n : ℕ) : (split σ n).IsBipartite := by
  simpa using (splitColor σ n).colorable

theorem split_connected (σ : F.Coloring Bool) (n : ℕ) (hF : F.Connected) :
    (split σ n).Connected :=
  (splitIso σ n).connected_iff.mpr (armed_connected σ moving n hF)

theorem split_no_isolated (σ : F.Coloring Bool) (n : ℕ)
    [Nonempty U] (hF : F.Connected) : ∀ v, ∃ w, (split σ n).Adj v w := by
  let u : U := Classical.choice inferInstance
  let : Nontrivial (Roots σ ⊕ Nonroots σ n) :=
    ⟨⟨.inl (.inr (apex σ moving u)),.inr (.inl u),by simp⟩⟩
  exact (split_connected σ n hF).preconnected.exists_adj_of_nontrivial

theorem split_rootsIndependent (σ : F.Coloring Bool) (n : ℕ)
    (hr : RootsIndependent F) : RootsIndependent (split σ n) := by
  rintro (r | b) (s | c) h
  all_goals obtain ⟨i,hi⟩ := (armed_adj_iff σ moving n _ _).mp h
  all_goals cases i with
  | inl z =>
    first
    | exact hr r s ((pathEdge_old_pair σ n z (.inl r) (.inl s)
        (Sym2.map.injective Sum.inr_injective hi)).2)
    | simp [armedEdge,pathEdge,reorder] at hi
  | inr u => simp [armedEdge,reorder,moving] at hi <;> cases hi.2

/-- Actual finite vertex type, not just a formal count recurrence. -/
theorem split_finite_vertices [Finite R] [Finite U] (σ : F.Coloring Bool) (n : ℕ) :
    Finite (Roots σ ⊕ Nonroots σ n) := inferInstance

/-- At most two fresh roots, and only labels with old nonroot witnesses. -/
theorem newRoot_card_le_two (σ : F.Coloring Bool) [Fintype (NewRoot σ)] :
    Fintype.card (NewRoot σ) ≤ 2 := by
  simpa using Fintype.card_le_of_injective (fun b : NewRoot σ => b.val) Subtype.val_injective

theorem split_apex_adj_old_nonroot_iff (σ : F.Coloring Bool) (n : ℕ)
    (b : NewRoot σ) (u : U) :
    (split σ n).Adj (.inl (.inr b)) (.inr (.inl u)) ↔ σ (.inr u) = b.val :=
  armed_apex_adj_moving_iff σ moving n b u

theorem split_apex_not_adj_middle (σ : F.Coloring Bool) (n : ℕ)
    (b : NewRoot σ) (z : OEdge F σ × Fin n) :
    ¬ (split σ n).Adj (.inl (.inr b)) (.inr (.inr z)) := by
  intro h
  obtain ⟨u,hu,_⟩ := (armed_apex_adj_iff σ moving n _ _).mp h
  cases hu

/-- The two labels remain distinct physical vertices regardless of parity. -/
theorem split_apices_distinct (σ : F.Coloring Bool) (n : ℕ)
    (b c : NewRoot σ) (hne : b.val ≠ c.val) :
    (Sum.inl (Sum.inr b) : Roots σ ⊕ Nonroots σ n) ≠ Sum.inl (Sum.inr c) := by
  intro h
  exact hne (congrArg Subtype.val (Sum.inr_injective (Sum.inl_injective h)))

@[simp] theorem splitColor_apex (σ : F.Coloring Bool) (n : ℕ) (b : NewRoot σ) :
    splitColor σ n (.inl (.inr b)) = !(oldColor n b.val) := rfl

/-- For EVEN path length both physical apices have proper color true. -/
theorem splitColor_apex_even (σ : F.Coloring Bool) (n : ℕ) (hn : n % 2 = 1)
    (b : NewRoot σ) : splitColor σ n (.inl (.inr b)) = true := by
  simp [splitColor_apex,oldColor,hn]

/-- For ODD path length the apex proper color is opposite its old label. -/
theorem splitColor_apex_odd (σ : F.Coloring Bool) (n : ℕ) (hn : n % 2 = 0)
    (b : NewRoot σ) : splitColor σ n (.inl (.inr b)) = !b.val := by
  simp [splitColor_apex,oldColor,hn]

/-- The edge enumeration is transported, not assumed. -/
def splitEdgeEquiv (σ : F.Coloring Bool) (n : ℕ) :
    (OEdge F σ × Fin (n+1)) ⊕ U ≃ (split σ n).edgeSet :=
  (armedEdgeEquiv σ moving n).trans (splitIso σ n).symm.mapEdgeSet

@[simp] theorem split_edge_count [Fintype R] [Fintype U]
    (σ : F.Coloring Bool) (n : ℕ) :
    (split σ n).edgeFinset.card = (n+1)*F.edgeFinset.card + Fintype.card U := by
  rw [edgeFinset_card,← Fintype.card_congr (splitEdgeEquiv σ n)]
  simp [Nat.mul_comm]

@[simp] theorem split_nonroot_count [Fintype R] [Fintype U]
    (σ : F.Coloring Bool) (n : ℕ) :
    Fintype.card (Nonroots σ n) = Fintype.card U + n*F.edgeFinset.card := by
  simp [Nonroots,Nat.mul_comm]

/-- Useful subtraction-free exact identity. -/
theorem split_edges_eq_nonroots_add [Fintype R] [Fintype U]
    (σ : F.Coloring Bool) (n : ℕ) :
    (split σ n).edgeFinset.card = Fintype.card (Nonroots σ n) + F.edgeFinset.card := by
  rw [split_edge_count,split_nonroot_count]
  ring

/-- An optional positive-length spelling of the same operation. -/
abbrev E (σ : F.Coloring Bool) (ell : ℕ) := split σ (ell-1)

theorem E_counts [Fintype R] [Fintype U] (σ : F.Coloring Bool) {ell : ℕ}
    (h : 1 ≤ ell) :
    Fintype.card (Nonroots σ (ell-1)) = Fintype.card U + (ell-1)*F.edgeFinset.card ∧
    (E σ ell).edgeFinset.card = ell*F.edgeFinset.card + Fintype.card U := by
  exact ⟨split_nonroot_count σ _,by rw [split_edge_count,Nat.sub_add_cancel h]⟩

end Rooted
end Erdos571.SplitApex
