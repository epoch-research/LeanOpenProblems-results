import FormalConjecturesUtil

/-! # The two-apex rooted subdivision

The old graph has vertices `R ⊕ A`, of which `R` are roots. Orient every old
edge from its `false` endpoint to its `true` endpoint. Subdivide it into a path
of length `k + 1` (so the parameter `k` is the **number of interior vertices**
on each path). Add two new roots, and join each old free vertex to the apex
corresponding to its **old** color. This two-apex construction applies to even
as well as odd path lengths.
-/

namespace Erdos571.AnchorGraph

open SimpleGraph

variable {V R A : Type*}

/-- Boolean proper coloring. -/
def Proper (T : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ ⦃v w : V⦄, T.Adj v w → c v ≠ c w

/-- Edges canonically oriented according to their initial vertex. -/
abbrev OE (T : SimpleGraph V) (c : V → Bool) :=
  {p : V × V // T.Adj p.1 p.2 ∧ c p.1 = false}

variable (T₀ : SimpleGraph V) (c₀ : V → Bool)

def edgePair (e : OE T₀ c₀) : Sym2 V := s(e.val.1,e.val.2)

lemma edgePair_injective (hc : Proper T₀ c₀) : Function.Injective (edgePair T₀ c₀) := by
  rintro ⟨⟨u,v⟩, huv, hu⟩ ⟨⟨x,y⟩, hxy, hx⟩ he
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · exact (hc huv (hu.trans hx.symm)).elim

lemma oe_target_color (hc : Proper T₀ c₀) (e : OE T₀ c₀) : c₀ e.val.2 = true := by
  have h := hc e.property.1
  rw [e.property.2] at h
  cases h' : c₀ e.val.2 <;> simp_all

/-- The oriented labels really do correspond bijectively to all old edges. -/
noncomputable def edgeEquiv (hc : Proper T₀ c₀) : OE T₀ c₀ ≃ T₀.edgeSet :=
  Equiv.ofBijective (fun e => (⟨edgePair T₀ c₀ e,e.property.1⟩ : T₀.edgeSet)) ⟨
    fun x y h => edgePair_injective _ _ hc (congrArg Subtype.val h), by
    rintro ⟨e,he⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : T₀.Adj x y := he
      by_cases h : c₀ x = false
      · exact ⟨⟨(x,y),hxy,h⟩,rfl⟩
      · have hy : c₀ y = false := by
          have hne := hc hxy
          cases h₁ : c₀ x <;> cases h₂ : c₀ y <;> simp_all
        exact ⟨⟨(y,x),hxy.symm,hy⟩,Subtype.ext (Sym2.eq_swap)⟩⟩

theorem natCard_OE (hc : Proper T₀ c₀) :
    Nat.card (OE T₀ c₀) = Nat.card T₀.edgeSet := Nat.card_congr (edgeEquiv _ _ hc)

variable (T : SimpleGraph (R ⊕ A)) (c : R ⊕ A → Bool) (k : ℕ)

abbrev NewRoot (R : Type*) := Bool ⊕ R
abbrev NewFree (T : SimpleGraph (R ⊕ A)) (c : R ⊕ A → Bool) (k : ℕ) := A ⊕ OE T c × Fin k
abbrev NewVertex (T : SimpleGraph (R ⊕ A)) (c : R ⊕ A → Bool) (k : ℕ) :=
  NewRoot R ⊕ NewFree T c k

def old : (R ⊕ A) → NewVertex T c k
  | .inl r => .inl (.inr r)
  | .inr a => .inr (.inl a)

lemma old_injective : Function.Injective (old T c k) := by
  rintro (x|x) (y|y) h <;> simp_all [old]

def apex (col : Bool) : NewVertex T c k := .inl (.inl col)
def mid (e : OE T c) (i : Fin k) : NewVertex T c k := .inr (.inr (e,i))

/-- An enumeration of one substituted path in order from `false` to `true`. -/
def atStep (e : OE T c) (i : Fin (k+2)) : NewVertex T c k :=
  if h₀ : i.val = 0 then old T c k e.val.1
  else if h₁ : i.val = k+1 then old T c k e.val.2
  else mid T c k e ⟨i.val-1, by have := i.isLt; omega⟩

@[simp] lemma atStep_zero (e : OE T c) : atStep T c k e 0 = old T c k e.val.1 := by
  simp [atStep]

@[simp] lemma atStep_last (e : OE T c) : atStep T c k e (Fin.last (k+1)) = old T c k e.val.2 := by
  simp [atStep]

@[simp] lemma atStep_inner (e : OE T c) (i : Fin k) :
    atStep T c k e i.succ.castSucc = mid T c k e i := by
  have hi := i.isLt
  simp [atStep,mid,hi.ne]

lemma old_ne_mid (v : R ⊕ A) (e : OE T c) (i : Fin k) : old T c k v ≠ mid T c k e i := by
  cases v <;> simp [old,mid]

lemma atStep_ne_apex (e : OE T c) (i : Fin (k+2)) (col : Bool) : atStep T c k e i ≠ apex T c k col := by
  have ho : ∀ v, old T c k v ≠ apex T c k col := by rintro (r|a) <;> simp [old,apex]
  unfold atStep
  split_ifs
  · exact ho _
  · exact ho _
  · simp [mid,apex]

lemma atStep_injective (e : OE T c) : Function.Injective (atStep T c k e) := by
  intro i j h
  have hi := i.isLt
  have hj := j.isLt
  have hu : e.val.1 ≠ e.val.2 := T.ne_of_adj e.property.1
  have ho := old_injective T c k
  apply Fin.ext
  unfold atStep at h
  split_ifs at h
  all_goals first | omega | exact False.elim (hu (ho h)) | exact False.elim (hu (ho h.symm))
                  | exact False.elim (old_ne_mid T c k _ _ _ h)
                  | exact False.elim (old_ne_mid T c k _ _ _ h.symm)
                  | skip
  simp only [mid,Sum.inr.injEq,Prod.mk.injEq,Fin.mk.injEq] at h
  omega

/-- Edge label: a spoke for every old free vertex, or a segment of a substituted path. -/
abbrev NewEdge (T : SimpleGraph (R ⊕ A)) (c : R ⊕ A → Bool) (k : ℕ) :=
  A ⊕ (OE T c × Fin (k+1))

def newEdge : NewEdge T c k → Sym2 (NewVertex T c k)
  | .inl a => s(apex T c k (c (.inr a)),old T c k (.inr a))
  | .inr (e,i) => s(atStep T c k e i.castSucc,atStep T c k e i.succ)

/-- Rooted operator: old roots have no spoke. -/
def graph : SimpleGraph (NewVertex T c k) :=
  SimpleGraph.fromEdgeSet (Set.range (newEdge T c k))

lemma edgeSet_graph : (graph T c k).edgeSet = Set.range (newEdge T c k) := by
  refine (SimpleGraph.edgeSet_eq_iff _ _).2 ⟨rfl,Set.disjoint_left.mpr ?_⟩
  rintro _ ⟨a|⟨e,i⟩,rfl⟩ hehe
  · cases hehe
  · change atStep T c k e i.castSucc = atStep T c k e i.succ at hehe
    have := congrArg Fin.val (atStep_injective T c k e hehe)
    simp at this

/-- Segment and spoke characterization suitable for constructing copies. -/
lemma adj_iff {u v : NewVertex T c k} : (graph T c k).Adj u v ↔
    ∃ e : NewEdge T c k, newEdge T c k e = s(u,v) := by
  change s(u,v) ∈ (graph T c k).edgeSet ↔ _
  rw [edgeSet_graph]; rfl

lemma adj_spoke (a : A) : (graph T c k).Adj (apex T c k (c (.inr a))) (old T c k (.inr a)) :=
  (adj_iff _ _ _).mpr ⟨.inl a,rfl⟩

lemma adj_step (e : OE T c) (i : Fin (k+1)) :
    (graph T c k).Adj (atStep T c k e i.castSucc) (atStep T c k e i.succ) :=
  (adj_iff _ _ _).mpr ⟨.inr (e,i),rfl⟩

private lemma mid_mem_of_pos (hk : 0 < k) (e : OE T c) (i : Fin (k+1)) :
    ∃ j : Fin k, mid T c k e j ∈ newEdge T c k (.inr (e,i)) := by
  have hi := i.isLt
  by_cases hii : i.val = k
  · let j : Fin k := ⟨k-1,by omega⟩
    have hj : j.succ.castSucc = i.castSucc := Fin.ext (by dsimp [j]; omega)
    refine ⟨j,?_⟩
    rw [← atStep_inner _ _ _ e j, hj]
    exact Sym2.mem_mk_left _ _
  · let j : Fin k := ⟨i.val,by omega⟩
    have hj : j.succ.castSucc = i.succ := Fin.ext rfl
    refine ⟨j,?_⟩
    rw [← atStep_inner _ _ _ e j, hj]
    exact Sym2.mem_mk_right _ _

private lemma eq_edge_of_mid_eq {e f : OE T c} {j : Fin k} {i : Fin (k+2)}
    (h : mid T c k e j = atStep T c k f i) : e = f := by
  unfold atStep at h
  split_ifs at h
  · exact False.elim (old_ne_mid _ _ _ _ _ _ h.symm)
  · exact False.elim (old_ne_mid _ _ _ _ _ _ h.symm)
  · exact congrArg Prod.fst <| Sum.inr.inj <| Sum.inr.inj h

lemma newEdge_injective (hc : Proper T c) : Function.Injective (newEdge T c k) := by
  have cross (a : A) (e : OE T c) (i : Fin (k+1)) :
      newEdge T c k (.inl a) ≠ newEdge T c k (.inr (e,i)) := by
    intro h
    rcases Sym2.eq_iff.mp h with ⟨h',_⟩|⟨h',_⟩ <;> exact atStep_ne_apex _ _ _ _ _ _ h'.symm
  rintro (a|⟨e,i⟩) (b|⟨f,j⟩) h
  · rcases Sym2.eq_iff.mp h with ⟨_,hb⟩|⟨hb,_⟩
    · simpa [old] using hb
    · cases hb
  · exact (cross _ _ _ h).elim
  · exact (cross _ _ _ h.symm).elim
  · have he : e = f := by
      rcases Nat.eq_zero_or_pos k with rfl|hk
      · have hi : i = 0 := Fin.ext (by simp)
        have hj : j = 0 := Fin.ext (by simp)
        subst i; subst j
        have hg : s(old T c 0 e.val.1,old T c 0 e.val.2) = s(old T c 0 f.val.1,old T c 0 f.val.2) := h
        apply edgePair_injective T c hc
        rcases Sym2.eq_iff.mp hg with ⟨hu,hv⟩|⟨hv,hu⟩
        · exact Sym2.eq_iff.mpr (.inl ⟨old_injective _ _ _ hu,old_injective _ _ _ hv⟩)
        · exact Sym2.eq_iff.mpr (.inr ⟨old_injective _ _ _ hv,old_injective _ _ _ hu⟩)
      · obtain ⟨l,hl⟩ := mid_mem_of_pos T c k hk e i
        rw [h] at hl
        rcases Sym2.mem_iff.mp hl with he|he <;> exact eq_edge_of_mid_eq T c k he
    subst f
    have hij : i = j := by
      rcases Sym2.eq_iff.mp h with ⟨hi,_⟩|⟨hi,hj⟩
      · exact Fin.ext (congrArg (fun q : Fin (k+2) => q.val) (atStep_injective T c k e hi))
      · have hi' := congrArg Fin.val (atStep_injective T c k e hi)
        have hj' := congrArg Fin.val (atStep_injective T c k e hj)
        simp at hi' hj'; omega
    subst j; rfl

theorem natCard_newFree [Finite R] [Finite A] (hc : Proper T c) :
    Nat.card (NewFree T c k) = Nat.card A + k * Nat.card T.edgeSet := by
  simp [NewFree,Nat.card_sum,Nat.card_prod,natCard_OE _ _ hc,mul_comm]

theorem natCard_edges [Finite R] [Finite A] (hc : Proper T c) :
    Nat.card (graph T c k).edgeSet = (k+1) * Nat.card T.edgeSet + Nat.card A := by
  rw [edgeSet_graph,Nat.card_range_of_injective (newEdge_injective _ _ _ hc)]
  simp [NewEdge,Nat.card_sum,Nat.card_prod,natCard_OE _ _ hc,mul_comm,add_comm]

/-- Old right endpoints land in the `true` color only at odd path length. -/
def color : NewVertex T c k → Bool
  | .inl (.inl b) => !(b && decide (k%2 = 0))
  | .inl (.inr r) => c (.inl r) && decide (k%2 = 0)
  | .inr (.inl a) => c (.inr a) && decide (k%2 = 0)
  | .inr (.inr (_,j)) => decide ((j.val+1)%2 = 1)

@[simp] lemma color_old (v : R ⊕ A) : color T c k (old T c k v) = (c v && decide (k%2=0)) := by
  cases v <;> rfl

@[simp] lemma color_atStep (hc : Proper T c) (e : OE T c) (i : Fin (k+2)) :
    color T c k (atStep T c k e i) = decide (i.val%2 = 1) := by
  unfold atStep; split_ifs with h₀ h₁
  · simp [e.property.2,h₀]
  · simp [oe_target_color T c hc e,h₁]; omega
  · change decide ((i.val-1+1)%2 = 1) = _
    congr 2; omega

theorem proper_color (hc : Proper T c) : Proper (graph T c k) (color T c k) := by
  intro u v huv
  obtain ⟨e,he⟩ := (adj_iff T c k).mp huv
  rcases e with a|⟨e,i⟩
  · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      cases h₁ : c (.inr a) <;> by_cases h₂ : k % 2 = 0 <;> simp [apex,color,old,h₁,h₂]
  · rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      simp only [color_atStep _ _ _ hc,Fin.val_castSucc,Fin.val_succ] <;>
      simp only [ne_eq,decide_eq_decide] <;> omega

end Erdos571.AnchorGraph
