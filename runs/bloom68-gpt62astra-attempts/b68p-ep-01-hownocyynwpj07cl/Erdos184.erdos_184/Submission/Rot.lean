import Submission.RotCover

/-! A cycle containing the closed neighborhood of all reachable ends of a
longest path. Its first vertex is the earliest original vertex adjacent to
any reachable end. -/
namespace EG184.RotProof
open Finset

variable {E : Edges} {V : Finset ℕ} {m : ℕ} {p q : ℕ → ℕ}

def Touch (E : Edges) (m : ℕ) (p : ℕ → ℕ) (i : ℕ) : Prop :=
  ∃ r ∈ ends E m p, s(p i,r) ∈ E

/-- At most one neighbor of the original end is in the last two positions. -/
lemma early_touch (hp : Path E V m p) (hm : Maximal E V m) (hOn : On E V)
    (hdeg : ∀ v ∈ V, 2 ≤ deg E v) : ∃ i, i+2 ≤ m ∧ Touch E m p i := by
  have hd := hdeg _ (hp.support m le_rfl)
  change 2 ≤ (nb E (p m)).card at hd
  have diff : ∃ x ∈ nb E (p m), x ≠ p (m-1) := by
    by_contra! hn
    have sub : nb E (p m) ⊆ {p (m-1)} := fun x hx => mem_singleton.mpr (hn x hx)
    have h := card_le_card sub
    rw [card_singleton] at h
    omega
  obtain ⟨x,hx,hdiff⟩ := diff
  obtain ⟨i,hi,rfl⟩ := end_spans hp hm hOn (mem_nb.mp hx)
  have h₁ : i ≠ m := fun h => (hOn _ _ (mem_nb.mp hx)).2.2 (congrArg p h.symm)
  have h₂ : i ≠ m-1 := fun h => hdiff (congrArg p h)
  exact ⟨i,by omega,p m,(Reach.start : Reach E m p p).end_mem,Sym2.eq_swap ▸ mem_nb.mp hx⟩

/-- If no earlier index touches the ends, no earlier index can be a pivot. -/
lemma fixed_prefix {j : ℕ} (hmin : ∀ i < j, ¬ Touch E m p i) (hq : Reach E m p q) :
    ∀ i ≤ j, q i = p i := by
  induction hq with
  | start => exact fun _ _ => rfl
  | @turn t prev k hk edge ih =>
    have hkj : j ≤ k := by
      by_contra! h
      exact hmin k h ⟨t m,prev.end_mem,by rwa [← ih k h.le]⟩
    intro i hi
    exact (rotate_prefix (hi.trans hkj)).trans (ih i hi)

/-- All ends avoid the strict prefix by injectivity of their own paths;
all their neighbors avoid it by the choice of `j`. -/
lemma suffix_covers (hp : Path E V m p) (hm : Maximal E V m) (hOn : On E V)
    {j : ℕ} (hj : j ≤ m) (hmin : ∀ i < j, ¬ Touch E m p i) (hq : Reach E m p q) :
    ∀ y ∈ closedEnds E m p, ∃ i, j ≤ i ∧ i ≤ m ∧ q i = y := by
  intro y hy
  rcases mem_closedEnds.mp hy with hr|⟨r,hr,he⟩
  · obtain ⟨t,ht,rfl⟩ := mem_ends.mp hr
    obtain ⟨i,hi,he⟩ := (hq.occurs _).mpr ((ht.occurs _).mp ⟨m,le_rfl,rfl⟩)
    refine ⟨i,?_,hi,he⟩
    by_contra! hij
    have hti : t i = t m := (fixed_prefix hmin ht i hij.le).trans
      ((fixed_prefix hmin hq i hij.le).symm.trans he)
    have := (ht.path hp).inj hi le_rfl hti
    omega
  · obtain ⟨t,ht,rfl⟩ := mem_ends.mp hr
    have ho := (ht.occurs _).mp (end_spans (ht.path hp) hm hOn (mem_nb.mp he))
    obtain ⟨i,hi,heq⟩ := (hq.occurs _).mpr ho
    refine ⟨i,?_,hi,heq⟩
    by_contra! hij
    apply hmin i hij
    refine ⟨t m,ht.end_mem,?_⟩
    rw [← fixed_prefix hmin hq i hij.le,heq,Sym2.eq_swap]
    exact mem_nb.mp he

private lemma pathEdges_of_chain {l : List ℕ} (h : l.IsChain (fun a b => s(a,b) ∈ E)) :
    pathEdges l ⊆ E := by
  induction h with
  | nil => simp [pathEdges]
  | singleton => simp [pathEdges]
  | cons_cons he _ ih => exact insert_subset he ih

/-- Turn the closed suffix of the indexed path into the vertex word required
by `cycleEdges` (without repeating its first vertex in the word). -/
lemma suffix_cycle (hq : Path E V m q) {j : ℕ} (hj : j+2 ≤ m) (hc : s(q m,q j) ∈ E) :
    ∃ l : List ℕ, l.Nodup ∧ 3 ≤ l.length ∧ cycleEdges l ⊆ E ∧ l.toFinset ⊆ V ∧
      ∀ i, j ≤ i → i ≤ m → q i ∈ l.toFinset := by
  let l := List.ofFn (fun i : Fin (m-j+1) => q (j+i.val))
  have bound (i : Fin (m-j+1)) : j+i.val ≤ m := by have := i.isLt; omega
  have hn : l ≠ [] := by simp [l]
  have first : l.take 1 = [q j] := by simp [l]
  have last : l.getLast? = some (q m) := by
    rw [List.getLast?_eq_some_getLast hn]
    apply congrArg some
    dsimp only [l]
    rw [List.getLast_ofFn]
    exact congrArg q (by dsimp; omega)
  have chain : l.IsChain (fun a b => s(a,b) ∈ E) := by
    apply List.isChain_ofFn.mpr
    intro i hi
    exact hq.edge (j+i) (by omega)
  refine ⟨l,?_,?_,?_,?_,?_⟩
  · apply List.nodup_ofFn_ofInjective
    intro a b he
    apply Fin.ext
    have := hq.inj (bound a) (bound b) he
    omega
  · change 3 ≤ (List.ofFn _).length
    rw [List.length_ofFn]
    omega
  · rw [cycleEdges,first]
    apply pathEdges_of_chain
    apply List.isChain_append.mpr
    refine ⟨chain,.singleton _,?_⟩
    intro x hx y hy
    have h₁ : q m = x := by simpa [last] using hx
    have h₂ : q j = y := by simpa using hy
    exact h₁ ▸ h₂ ▸ hc
  · intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp hx)
    exact hq.support _ (bound i)
  · intro i hji hi
    apply List.mem_toFinset.mpr
    apply List.mem_ofFn.mpr
    exact ⟨⟨i-j,by omega⟩,congrArg q (by dsimp; omega)⟩

end EG184.RotProof

namespace EG184
open RotProof

/-- The closed neighborhood of the reachable ends is small and lies on one simple cycle. -/
theorem rotation_witness : ∀ (E : Edges) (V : Finset ℕ), On E V → V.Nonempty →
    (∀ v ∈ V, 2 ≤ deg E v) → ∃ (l : List ℕ) (R U : Finset ℕ), l.Nodup ∧ 3 ≤ l.length ∧
    cycleEdges l ⊆ E ∧ l.toFinset ⊆ V ∧ R.Nonempty ∧ R ⊆ U ∧ U ⊆ l.toFinset ∧
    U.card ≤ 3*R.card ∧ (∀ v ∈ R, nb E v ⊆ U) := by
  classical
  intro E V hOn hne hdeg
  obtain ⟨m,p,hp,hm⟩ := longest E V hne
  obtain ⟨a,ha,hta⟩ := early_touch hp hm hOn hdeg
  have ex : ∃ i, Touch E m p i := ⟨a,hta⟩
  let j := Nat.find ex
  have hja : j ≤ a := Nat.find_min' ex hta
  have hj : j+2 ≤ m := by omega
  have hmin : ∀ i < j, ¬ Touch E m p i := fun _ hi => Nat.find_min ex hi
  obtain ⟨r,hr,he⟩ : Touch E m p j := Nat.find_spec ex
  obtain ⟨q,hq,rfl⟩ := mem_ends.mp hr
  have close : s(q m,q j) ∈ E := by rw [fixed_prefix hmin hq j le_rfl,Sym2.eq_swap]; exact he
  obtain ⟨l,hs,hl,hE,hV,hcontains⟩ := suffix_cycle (hq.path hp) hj close
  refine ⟨l,ends E m p,closedEnds E m p,hs,hl,hE,hV,
    ⟨_,(Reach.start : Reach E m p p).end_mem⟩,?_,?_,closed_card hp hm hOn,?_⟩
  · exact fun _ h => mem_closedEnds.mpr (Or.inl h)
  · intro y hy
    obtain ⟨i,hji,hi,rfl⟩ := suffix_covers hp hm hOn (by omega : j ≤ m) hmin hq y hy
    exact hcontains i hji hi
  · exact fun r hr y hy => mem_closedEnds.mpr (Or.inr ⟨r,hr,hy⟩)

end EG184
