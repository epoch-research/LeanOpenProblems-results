import Submission.BalancedTreeAllocation

/-!
# Split-apex foundation: literal edges and private subdivision paths

The parameter `n` counts new middles: every old edge becomes a path of
length `n+1`. Edges are oriented by the *old* Boolean coloring solely to
name their private middles. `Armed` adds one arm at each vertex of a specified
embedded moving set. Its apex labels are the used OLD colors, not the proper
colors after subdivision. No unused apex is included.
-/

noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace Erdos571.SplitApex
open SimpleGraph Finset RootedGraph AlgebraicLower.Union

variable {V M : Type*} {F : SimpleGraph V}

/-- Exactly one orientation of each old edge, from old color false to true. -/
abbrev OEdge (F : SimpleGraph V) (σ : F.Coloring Bool) :=
  {p : V × V // F.Adj p.1 p.2 ∧ σ p.1 = false ∧ σ p.2 = true}

namespace OEdge
variable (σ : F.Coloring Bool)
def left (e : OEdge F σ) : V := e.val.1
def right (e : OEdge F σ) : V := e.val.2
@[simp] theorem left_color (e : OEdge F σ) : σ (left σ e) = false := e.property.2.1
@[simp] theorem right_color (e : OEdge F σ) : σ (right σ e) = true := e.property.2.2
theorem adjacent (e : OEdge F σ) : F.Adj (left σ e) (right σ e) := e.property.1
theorem ne (e : OEdge F σ) : left σ e ≠ right σ e := (adjacent σ e).ne

def toEdge (e : OEdge F σ) : F.edgeSet := ⟨s(left σ e, right σ e), adjacent σ e⟩

theorem toEdge_injective : Function.Injective (toEdge σ) := by
  intro e f h
  have h' := congrArg Subtype.val h
  change s(left σ e, right σ e) = s(left σ f, right σ f) at h'
  rcases Sym2.eq_iff.mp h' with h' | h'
  · exact Subtype.ext (Prod.ext h'.1 h'.2)
  · have hc := congrArg σ h'.1
    simp only [left_color, right_color] at hc
    cases hc

theorem toEdge_surjective : Function.Surjective (toEdge σ) := by
  rintro ⟨⟨x,y⟩,h⟩
  have hc := σ.valid h
  cases hx : σ x <;> cases hy : σ y
  · exact (hc (hx.trans hy.symm)).elim
  · exact ⟨⟨(x,y),h,hx,hy⟩,rfl⟩
  · exact ⟨⟨(y,x),h.symm,hy,hx⟩,Subtype.ext Sym2.eq_swap⟩
  · exact (hc (hx.trans hy.symm)).elim

/-- This bijects with unordered actual edges; no oriented doubling occurs. -/
def equiv : OEdge F σ ≃ F.edgeSet :=
  Equiv.ofBijective (toEdge σ) ⟨toEdge_injective σ,toEdge_surjective σ⟩

@[simp] theorem equiv_val (e : OEdge F σ) :
    (equiv σ e).val = s(left σ e,right σ e) := rfl

@[simp] theorem card [Fintype V] (σ : F.Coloring Bool) :
    Fintype.card (OEdge F σ) = F.edgeFinset.card := by
  rw [edgeFinset_card]
  exact Fintype.card_congr (equiv σ)
end OEdge

/-- Old vertices and private middles. All these middles will be nonroots. -/
abbrev SubVertex (F : SimpleGraph V) (σ : F.Coloring Bool) (n : ℕ) :=
  V ⊕ (OEdge F σ × Fin n)

/-- Position zero is the left endpoint; position `n+1` is the right endpoint. -/
def point (σ : F.Coloring Bool) (n : ℕ) (e : OEdge F σ) (i : Fin (n+2)) :
    SubVertex F σ n :=
  if h : i.val = 0 then .inl (OEdge.left σ e)
  else if h' : i.val = n+1 then .inl (OEdge.right σ e)
  else .inr (e,⟨i.val-1,by have := i.isLt; omega⟩)

@[simp] theorem point_zero (σ : F.Coloring Bool) (n : ℕ) (e : OEdge F σ) :
    point σ n e 0 = .inl (OEdge.left σ e) := by simp [point]

@[simp] theorem point_last (σ : F.Coloring Bool) (n : ℕ) (e : OEdge F σ) :
    point σ n e (Fin.last (n+1)) = .inl (OEdge.right σ e) := by simp [point]

@[simp] theorem point_middle (σ : F.Coloring Bool) (n : ℕ) (e : OEdge F σ) (i : Fin n) :
    point σ n e ⟨i.val+1,by omega⟩ = .inr (e,i) := by
  have := i.isLt
  simp [point,show i.val ≠ n by omega]

@[simp] theorem point_eq_middle (σ : F.Coloring Bool) (n : ℕ)
    (e f : OEdge F σ) (i : Fin (n+2)) (k : Fin n) :
    point σ n e i = .inr (f,k) ↔ e = f ∧ i.val = k.val+1 := by
  have := i.isLt
  have := k.isLt
  unfold point
  split_ifs with h₀ h₁
  · constructor
    · intro h; cases h
    · rintro ⟨_,h⟩; omega
  · constructor
    · intro h; cases h
    · rintro ⟨_,h⟩; omega
  · rw [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff]
    exact and_congr_right (fun _ => by change i.val-1 = k.val ↔ i.val = k.val+1; omega)

theorem point_injective (σ : F.Coloring Bool) (n : ℕ) (e : OEdge F σ) :
    Function.Injective (point σ n e) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have he := OEdge.ne σ e
  unfold point at h
  split_ifs at h <;>
    simp only [Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, true_and, Fin.ext_iff] at h
  all_goals first | contradiction | exact (he h).elim | exact (he h.symm).elim | (apply Fin.ext; omega)

/-- One actual segment for each old edge and each of its `n+1` steps. -/
def pathEdge (σ : F.Coloring Bool) (n : ℕ) (z : OEdge F σ × Fin (n+1)) :
    Sym2 (SubVertex F σ n) :=
  s(point σ n z.1 z.2.castSucc, point σ n z.1 z.2.succ)

theorem pathEdge_not_diag (σ : F.Coloring Bool) (n : ℕ) (z : OEdge F σ × Fin (n+1)) :
    ¬ (pathEdge σ n z).IsDiag := by
  rw [pathEdge, Sym2.mk_isDiag_iff]
  intro h
  have := congrArg Fin.val (point_injective σ n z.1 h)
  simp at this

@[simp] theorem middle_mem_pathEdge (σ : F.Coloring Bool) (n : ℕ)
    (e f : OEdge F σ) (k : Fin n) (i : Fin (n+1)) :
    Sum.inr (e,k) ∈ pathEdge σ n (f,i) ↔
      e = f ∧ (i.val = k.val ∨ i.val = k.val+1) := by
  simp only [pathEdge, Sym2.mem_iff, eq_comm (a := Sum.inr (e,k)), point_eq_middle,
    Fin.val_castSucc, Fin.val_succ]
  constructor
  · rintro (⟨h,h'⟩ | ⟨h,h'⟩) <;> exact ⟨h.symm,by omega⟩
  · rintro ⟨rfl,h | h⟩
    · exact Or.inr ⟨rfl,by omega⟩
    · exact Or.inl ⟨rfl,h⟩

theorem pathEdge_has_middle (σ : F.Coloring Bool) {n : ℕ} (hn : 0 < n)
    (z : OEdge F σ × Fin (n+1)) :
    ∃ k : Fin n, Sum.inr (z.1,k) ∈ pathEdge σ n z := by
  by_cases h : z.2.val < n
  · exact ⟨⟨z.2.val,h⟩,(middle_mem_pathEdge σ n _ _ _ _).mpr ⟨rfl,Or.inl rfl⟩⟩
  · refine ⟨⟨n-1,by omega⟩,(middle_mem_pathEdge σ n _ _ _ _).mpr ⟨rfl,Or.inr ?_⟩⟩
    have := z.2.isLt
    dsimp
    omega

theorem pathEdge_injective (σ : F.Coloring Bool) (n : ℕ) :
    Function.Injective (pathEdge σ n) := by
  intro ⟨e,i⟩ ⟨f,j⟩ h
  have hef : e = f := by
    cases n with
    | zero =>
      have hi : i = 0 := by apply Fin.ext; have := i.isLt; omega
      have hj : j = 0 := by apply Fin.ext; have := j.isLt; omega
      subst i; subst j
      simp only [pathEdge, point, Fin.val_castSucc, Fin.val_zero, ↓reduceDIte,
        Fin.val_succ, Nat.zero_add, Nat.one_ne_zero] at h
      apply OEdge.toEdge_injective σ
      apply Subtype.ext
      exact (Sym2.map.injective Sum.inl_injective) h
    | succ n =>
      obtain ⟨k,hk⟩ := pathEdge_has_middle σ (Nat.succ_pos n) (e,i)
      rw [h, middle_mem_pathEdge] at hk
      exact hk.1
  subst f
  have hij : i = j := by
    rcases Sym2.eq_iff.mp h with h | h
    · exact Fin.castSucc_injective _ (point_injective σ n e h.1)
    · have h₁ := congrArg Fin.val (point_injective σ n e h.1)
      have h₂ := congrArg Fin.val (point_injective σ n e h.2)
      simp only [Fin.val_castSucc,Fin.val_succ] at h₁ h₂
      omega
  exact congrArg (fun k => (e,k)) hij

/-- Labels are old colors with an actual moving vertex. They remain distinct
when `n+1` is even and the resulting apex proper colors coincide. -/
abbrev Used (σ : F.Coloring Bool) (move : M ↪ V) :=
  {b : Bool // ∃ m, σ (move m) = b}

abbrev ArmedVertex (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ) :=
  Used σ move ⊕ SubVertex F σ n

def apex (σ : F.Coloring Bool) (move : M ↪ V) (m : M) : Used σ move :=
  ⟨σ (move m),⟨m,rfl⟩⟩

/-- The exact edge list: all subdivision segments, plus ONLY moving-vertex arms. -/
def armedEdge (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ) :
    (OEdge F σ × Fin (n+1)) ⊕ M → Sym2 (ArmedVertex σ move n)
  | .inl z => (pathEdge σ n z).map Sum.inr
  | .inr m => s(Sum.inl (apex σ move m),Sum.inr (Sum.inl (move m)))

theorem armedEdge_not_diag (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ)
    (i : (OEdge F σ × Fin (n+1)) ⊕ M) : ¬ (armedEdge σ move n i).IsDiag := by
  cases i with
  | inl z => simpa [armedEdge,pathEdge] using pathEdge_not_diag σ n z
  | inr m => simp [armedEdge]

theorem armedEdge_injective (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ) :
    Function.Injective (armedEdge σ move n) := by
  rintro (z | m) (w | k) h
  · exact congrArg Sum.inl (pathEdge_injective σ n (Sym2.map.injective Sum.inr_injective h))
  · simp [armedEdge,pathEdge] at h
  · simp [armedEdge,pathEdge] at h
  · simp only [armedEdge,Sym2.eq_iff,Sum.inl.injEq,Sum.inr.injEq,
      Sum.inl_ne_inr,Sum.inr_ne_inl,false_and,or_false] at h
    exact congrArg Sum.inr (move.injective h.2)

/-- Ordinary split-armed subdivision, reusable without any rooted-graph convention. -/
def armed (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ) :
    SimpleGraph (ArmedVertex σ move n) :=
  fromEdgeSet (Set.range (armedEdge σ move n))

@[simp] theorem armed_edgeSet (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ) :
    (armed σ move n).edgeSet = Set.range (armedEdge σ move n) := by
  rw [armed,edgeSet_fromEdgeSet,sdiff_eq_left]
  exact Set.disjoint_left.mpr (by rintro _ ⟨i,rfl⟩ h; exact armedEdge_not_diag σ move n i h)

/-- A bijection to the actual unordered edge set. -/
def armedEdgeEquiv (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ) :
    (OEdge F σ × Fin (n+1)) ⊕ M ≃ (armed σ move n).edgeSet :=
  Equiv.ofBijective (fun i => ⟨armedEdge σ move n i,by rw [armed_edgeSet]; exact ⟨i,rfl⟩⟩)
    ⟨fun _ _ h => armedEdge_injective σ move n (congrArg Subtype.val h),by
      rintro ⟨e,he⟩
      rw [armed_edgeSet] at he
      obtain ⟨i,rfl⟩ := he
      exact ⟨i,rfl⟩⟩

@[simp] theorem armedEdgeEquiv_val (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ)
    (i : (OEdge F σ × Fin (n+1)) ⊕ M) :
    (armedEdgeEquiv σ move n i).val = armedEdge σ move n i := rfl

/-- Exact adjacency, including the absence of all extra edges. -/
theorem armed_adj_iff (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ)
    (x y : ArmedVertex σ move n) :
    (armed σ move n).Adj x y ↔ ∃ i, armedEdge σ move n i = s(x,y) := by
  change s(x,y) ∈ (armed σ move n).edgeSet ↔ _
  rw [armed_edgeSet]
  rfl

@[simp] theorem armed_card_edges [Fintype V] [Fintype M]
    (σ : F.Coloring Bool) (move : M ↪ V) (n : ℕ) :
    (armed σ move n).edgeFinset.card = (n+1)*F.edgeFinset.card + Fintype.card M := by
  rw [edgeFinset_card,← Fintype.card_congr (armedEdgeEquiv σ move n)]
  simp [Nat.mul_comm]

/-- The envelope arms ALL vertices of its ordinary input graph. -/
abbrev envelope (σ : F.Coloring Bool) (n : ℕ) := armed σ (Function.Embedding.refl V) n

end Erdos571.SplitApex
