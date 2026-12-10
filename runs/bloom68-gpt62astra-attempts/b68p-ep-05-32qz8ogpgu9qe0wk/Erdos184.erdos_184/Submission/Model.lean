import FormalConjecturesUtil

/-! Finite edge sets and calculus for successively removing paid pieces. -/
namespace EG184

abbrev Edges (V : Type*) := Finset (Sym2 V)

variable {V : Type*} [DecidableEq V]

def verts (E : Edges V) : Finset V := E.biUnion Sym2.toFinset

def Simple (E : Edges V) : Prop := ∀ e ∈ E, ¬ e.IsDiag

def Meets (S : Finset V) (e : Sym2 V) : Prop := ∃ x ∈ S, x ∈ e

def Covers (S : Finset V) (E : Edges V) : Prop := ∀ e ∈ E, Meets S e

def nb (E : Edges V) (x : V) : Finset V := (verts E).filter (fun y => s(x,y) ∈ E)

def deg (E : Edges V) (x : V) : ℕ := (nb E x).card

def pathEdges (l : List V) : Edges V := (List.zipWith (fun x y => s(x,y)) l l.tail).toFinset

def circEdges (x : V) (xs : List V) : Edges V := pathEdges (x :: (xs ++ [x]))

def Circ (C : Edges V) : Prop := ∃ (x : V) (xs : List V), (x::xs).Nodup ∧ 2 ≤ xs.length ∧ C = circEdges x xs

structure Path (V : Type*) where
  first : V
  mid : List V
  last : V
  simple : (first :: (mid ++ [last])).Nodup

def Path.vs (p : Path V) : List V := p.first :: (p.mid ++ [p.last])
def Path.edges (p : Path V) : Edges V := pathEdges p.vs
def Path.ends (p : Path V) : Finset V := {p.first, p.last}

/-- Certificate that `E` can be paid for using at most `k` pieces. -/
inductive Pay : Edges V → ℕ → Prop
  | zero : Pay ∅ 0
  | single (e : Sym2 V) : Pay {e} 1
  | circ {C : Edges V} : Circ C → Pay C 1
  | add {E F : Edges V} {k j : ℕ} : Pay E k → Pay F j → Disjoint E F → Pay (E ∪ F) (k+j)
  | mono {E : Edges V} {k j : ℕ} : Pay E k → k ≤ j → Pay E j

def Strip (E R : Edges V) (k : ℕ) : Prop := R ⊆ E ∧ Pay (E \ R) k

lemma verts_mono {E F : Edges V} (h : E ⊆ F) : verts E ⊆ verts F := by
  intro x hx; obtain ⟨e, he, hm⟩ := Finset.mem_biUnion.mp hx; exact Finset.mem_biUnion.mpr ⟨e,h he,hm⟩

lemma mem_verts {x : V} {E : Edges V} : x ∈ verts E ↔ ∃ e ∈ E, x ∈ e := by simp [verts]

@[simp] lemma mem_nb {E : Edges V} {x y : V} : y ∈ nb E x ↔ s(x,y) ∈ E := by
  simp only [nb, Finset.mem_filter, and_iff_right_iff_imp]; intro h
  exact mem_verts.mpr ⟨_, h, Sym2.mem_mk_right _ _⟩

lemma Simple.mono {E F : Edges V} (h : Simple F) (hs : E ⊆ F) : Simple E := fun e he => h e (hs he)

lemma Pay.singles (E : Edges V) : Pay E E.card := by
  induction E using Finset.induction with
  | empty => exact Pay.zero
  | @insert e E he ih => simpa [he, Nat.add_comm] using (Pay.single e).add ih (by simpa using he)

lemma Pay.biUnion {ι : Type*} {I : Finset ι} {Es : ι → Edges V} {ks : ι → ℕ}
    (h : ∀ i ∈ I, Pay (Es i) (ks i)) (hd : (I : Set ι).PairwiseDisjoint Es) :
    Pay (I.biUnion Es) (∑ i ∈ I, ks i) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using (Pay.zero (V := V))
  | @insert i I hi ih =>
    have hs : (I : Set ι) ⊆ ↑(insert i I) := Finset.coe_subset.mpr (Finset.subset_insert _ _)
    have hI := ih (fun j hj => h _ (hs hj)) (hd.subset hs)
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    refine (h _ (Finset.mem_insert_self ..)).add hI ?_
    refine Finset.disjoint_left.mpr fun e he he' => ?_
    obtain ⟨j, hj, he'⟩ := Finset.mem_biUnion.mp he'
    exact Finset.disjoint_left.mp (hd (Finset.mem_insert_self ..) (hs hj) (fun hij => hi (hij ▸ hj))) he he'

lemma Strip.refl (E : Edges V) : Strip E E 0 := ⟨le_rfl, by simp [Pay.zero]⟩

lemma Strip.trans {E F R : Edges V} {i j : ℕ} (h : Strip E F i) (h' : Strip F R j) :
    Strip E R (i+j) := by
  refine ⟨h'.1.trans h.1, ?_⟩
  have hd : Disjoint (E\F) (F\R) := Finset.disjoint_left.mpr (fun _ hx hy => (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).1)
  have eq : E\R = (E\F) ∪ (F\R) := by
    ext e; simp only [Finset.mem_sdiff, Finset.mem_union]; have hsub : e ∈ F → e ∈ E := fun he => h.1 he; have hsub' : e ∈ R → e ∈ F := fun he => h'.1 he; tauto
  rw [eq]; exact h.2.add h'.2 hd

/-- Abstract input used only at the bounded-parameter near layers. -/
def PowerThin (V : Type*) [DecidableEq V] : Prop :=
  ∃ C : ℕ, ∀ (E : Edges V) (A : Finset V) (n p : ℕ), Simple E → verts E ⊆ A → A.card ≤ n →
    2 ≤ p → E.card ≤ n * p^1000000 → ∃ R, Strip E R (C*A.card) ∧ R.card ≤ C*n*p

/-- Distinct endpoint input used by the rooted matching kernel. -/
def EndPaths (V : Type*) [DecidableEq V] : Prop :=
  ∀ (E : Edges V) (A : Finset V), Simple E → verts E ⊆ A → ∃ (F : Finset (Path V)),
    (∀ p ∈ F, p.edges ⊆ E) ∧ (F : Set (Path V)).PairwiseDisjoint Path.edges ∧
    (F : Set (Path V)).PairwiseDisjoint Path.ends ∧ F.card ≤ A.card ∧
    (E \ F.biUnion Path.edges).card ≤ 2*A.card

end EG184
