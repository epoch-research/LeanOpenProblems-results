import Submission.E571.PhysicalRouting

/-! Root a finite kernel at one marked tip. Every bond is indexed *once* by
its farther endpoint. This lets us select a whole incoming bond, including
its private child center when appropriate, before descending farther. -/
noncomputable section
open SimpleGraph Function Finset
open scoped Classical
namespace Erdos571.Upper.FourBond
variable (K : Kernel)

def depth (x : K.A) := K.D.dist x K.tip0

private theorem earlier (x : K.A) (hx : x ≠ K.tip0) : ∃ y, K.D.Adj y x ∧ depth K y < depth K x := by
  obtain ⟨p,hp⟩ := K.tree.connected.exists_walk_length_eq_dist x K.tip0
  generalize ht : K.tip0 = t at p hp hx
  cases p with
  | nil => contradiction
  | cons h p =>
    refine ⟨_,h.symm,?_⟩
    simp only [depth,ht,← hp,SimpleGraph.Walk.length_cons]
    exact Nat.lt_succ_of_le (SimpleGraph.dist_le p)

def parent (x : K.A) : K.A := if h : x = K.tip0 then x else (earlier K x h).choose

theorem parent_spec {x : K.A} (hx : x ≠ K.tip0) :
    K.D.Adj (parent K x) x ∧ depth K (parent K x) < depth K x := by
  simpa only [parent,dif_neg hx] using (earlier K x hx).choose_spec

/-- A true terminal different from the starting tip cannot be a parent. -/
theorem parent_cell {x : K.A} (hx : x ≠ K.tip0) (hp : parent K x ≠ K.tip0) : K.IsCell (parent K x) := by
  intro h
  obtain ⟨_,_,uniq⟩ := degree_eq_one_iff_existsUnique_adj.mp h
  obtain ⟨ha,hd⟩ := parent_spec K hx
  obtain ⟨hb,hd'⟩ := parent_spec K hp
  have e := (uniq _ ha).trans (uniq _ hb.symm).symm
  rw [← e] at hd'; omega

abbrev Child := {x : K.A // x ≠ K.tip0}

def incoming (x : Child K) : K.D.edgeSet := ⟨s(parent K x.val,x.val),(parent_spec K x.prop).1⟩

/-- No loop/double counting: the strictly depth-increasing orientation is
injective, and there are exactly `#nodes - 1` actual bonds. -/
def edgeOfChild : Child K ≃ K.D.edgeSet := Equiv.ofBijective (incoming K) <|
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro a b he
    have hh : s(parent K a.val,a.val) = s(parent K b.val,b.val) := congrArg Subtype.val he
    rcases Sym2.eq_iff.mp hh with h | ⟨h₁,h₂⟩
    · exact Subtype.ext h.2
    · have h := (parent_spec K a.prop).2; have h' := (parent_spec K b.prop).2
      rw [h₁,h₂] at h; omega, by
    change Fintype.card {x : K.A // ¬x = K.tip0} = _
    rw [Fintype.card_subtype_compl, K.card_nodes]
    simp [Kernel.bonds, Nat.card_eq_fintype_card]⟩

theorem orientation (e : K.D.edgeSet) (x : Child K) (hx : edgeOfChild K x = e) :
    (parent K x.val = e.val.out.1 ∧ x.val = e.val.out.2) ∨
    (parent K x.val = e.val.out.2 ∧ x.val = e.val.out.1) := by
  apply Sym2.eq_iff.mp
  exact (congrArg Subtype.val hx).trans (Quot.out_eq e.val).symm

/-- Finite tree growth with physically disjoint packets. A packet has a
unary validity condition and, off the root, a condition relating it to the
parent's packet. No independence between physical coordinates is presumed. -/
theorem packets {C V : Type*} [Nonempty C] (foot : K.A → C → Finset V) (ok : K.A → C → Prop)
    (join : K.A → C → C → Prop) (ban : Finset V) (m P : ℕ)
    (size : ∀ x c, (foot x c).card ≤ m) (budget : ban.card + Fintype.card K.A * m ≤ P)
    (pick : ∀ x prev (S : Finset V), S.card ≤ P → ban ⊆ S → (x ≠ K.tip0 → ok (parent K x) prev) →
      ∃ c, ok x c ∧ (x ≠ K.tip0 → join x prev c) ∧ Disjoint (foot x c) S) :
    ∃ f : K.A → C, (∀ x, ok x (f x) ∧ Disjoint (foot x (f x)) ban) ∧
      (∀ x, x ≠ K.tip0 → join x (f (parent K x)) (f x)) ∧
      Pairwise (fun x y => Disjoint (foot x (f x)) (foot y (f y))) := by
  classical
  have build (s : Finset K.A) (closed : ∀ x ∈ s, x ≠ K.tip0 → parent K x ∈ s) :
      ∃ f : K.A → C, (∀ x ∈ s, ok x (f x) ∧ Disjoint (foot x (f x)) ban) ∧
        (∀ x ∈ s, x ≠ K.tip0 → join x (f (parent K x)) (f x)) ∧
        (s : Set K.A).PairwiseDisjoint (fun x => foot x (f x)) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      rcases s.eq_empty_or_nonempty with rfl | hs
      · exact ⟨fun _ => Classical.arbitrary C,by simp,by simp,by simp⟩
      obtain ⟨x,hx,mx⟩ := exists_max_image s (depth K) hs
      let t := s.erase x
      have par {y} (hy : y ∈ s) (hne : y ≠ K.tip0) : parent K y ∈ t := by
        refine mem_erase.mpr ⟨?_,closed y hy hne⟩
        intro e; have h := (parent_spec K hne).2; rw [e] at h; exact (mx y hy).not_gt h
      obtain ⟨f,hf,hj,dis⟩ := ih t (erase_ssubset hx) (fun y hy => par (mem_erase.mp hy).2)
      let used := t.biUnion (fun y => foot y (f y))
      have hsize : used.card ≤ Fintype.card K.A * m :=
        (card_biUnion_le_card_mul t _ m (fun y _ => size y _)).trans (Nat.mul_le_mul_right _ t.card_le_univ)
      obtain ⟨c,hc,hcx,apart⟩ := pick x (f (parent K x)) (ban ∪ used)
        ((card_union_le ..).trans ((Nat.add_le_add_left hsize _).trans budget)) subset_union_left (fun hn => (hf _ (par hx hn)).1)
      let f' := Function.update f x c
      have keep {y} (hy : y ∈ t) : f' y = f y := Function.update_of_ne (mem_erase.mp hy).1 ..
      have atx : f' x = c := Function.update_self ..
      obtain ⟨away,other⟩ := disjoint_union_right.mp apart
      refine ⟨f',?_,?_,?_⟩
      · intro y hy
        by_cases he : y = x
        · subst y; rw [atx]; exact ⟨hc,away⟩
        · have h := mem_erase.mpr ⟨he,hy⟩; rw [keep h]; exact hf y h
      · intro y hy hn; rw [keep (par hy hn)]
        by_cases he : y = x
        · subst y; rw [atx]; exact hcx hn
        · have h := mem_erase.mpr ⟨he,hy⟩; rw [keep h]; exact hj y h hn
      · have he : s = insert x t := (insert_erase hx).symm
        rw [he,coe_insert,Set.pairwiseDisjoint_insert_of_notMem (show x ∉ (t : Set K.A) from notMem_erase x s)]
        refine ⟨fun a ha b hb ne => ?_,fun y hy => ?_⟩
        · change Disjoint (foot a (f' a)) (foot b (f' b)); rw [keep ha,keep hb]; exact dis ha hb ne
        · rw [atx,keep hy]
          exact disjoint_of_subset_right (fun _ h => mem_biUnion.mpr ⟨y,hy,h⟩) other
  obtain ⟨f,hf,hj,dis⟩ := build univ (by simp)
  exact ⟨f,fun x => hf x (mem_univ x),fun x => hj x (mem_univ x),fun x y hn => dis (mem_univ x) (mem_univ y) hn⟩

end Erdos571.Upper.FourBond
