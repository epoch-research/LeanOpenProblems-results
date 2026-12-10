import Submission.PivotEdit
import Submission.PathSchedule

/-! Augmenting rotation of a path family. The two branches of each blocked path
at the pivot are reversed independently along an alternating chain. -/
namespace Erdos184Paths

universe u
variable {V : Type u} {I : Type*}

/-- The orbit of `v` under a partial injection with no predecessor of `v`
forms a chain ending at some point outside the domain. The final identity is
the telescoping (with no group operation needed) along its edges. -/
private theorem chain_finset [Fintype V] [DecidableEq V] (v forbid : V) (hv : v ≠ forbid)
    (B : V → Prop) (f : V → V)
    (hinj : Set.InjOn f {x | B x}) (hvf : ∀ x, B x → f x ≠ v)
    (huf : ∀ x, B x → f x ≠ forbid) :
    ∃ (T : Finset V) (r : V), (∀ x ∈ T, B x) ∧ ¬ B r ∧ r ≠ forbid ∧
      v ∉ T.image f ∧ r ∉ T ∧ insert v (T.image f) = insert r T := by
  classical
  let rel (x y : V) := B x ∧ f x = y
  let R : Finset V := Finset.univ.filter (Relation.ReflTransGen rel v)
  let T := R.filter B
  have memR (x : V) : x ∈ R ↔ Relation.ReflTransGen rel v x := by simp [R]
  have memT (x : V) : x ∈ T ↔ x ∈ R ∧ B x := Finset.mem_filter
  have hforbid (x : V) (h : x ∈ R) : x ≠ forbid := by
    cases (memR x).mp h with
    | refl => exact hv
    | tail h h' => exact h'.2 ▸ huf _ h'.1
  have hno : v ∉ T.image f := by
    rintro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    exact hvf x ((memT x).mp hx).2 he
  have hR : insert v (T.image f) = R := by
    ext x
    constructor
    · intro h
      rcases Finset.mem_insert.mp h with rfl | h
      · exact (memR _).mpr .refl
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h
        rcases (memT _).mp ha with ⟨ha, hb⟩
        exact (memR _).mpr (((memR _).mp ha).tail ⟨hb, rfl⟩)
    · intro h
      cases (memR x).mp h with
      | refl => simp
      | @tail a b h h' =>
        exact Finset.mem_insert_of_mem <| Finset.mem_image.mpr
          ⟨a, (memT a).mpr ⟨(memR a).mpr h, h'.1⟩, h'.2⟩
  have hi : (T.image f).card = T.card := Finset.card_image_of_injOn
    (hinj.mono (fun x hx => ((memT x).mp hx).2))
  have hcard : R.card = T.card + 1 := by rw [← hR, Finset.card_insert_of_notMem hno, hi]
  have hT : T ⊆ R := Finset.filter_subset _ _
  have hone : (R \ T).card = 1 := by rw [Finset.card_sdiff_of_subset hT, hcard]; omega
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hone
  have hr0 : r ∈ R \ T := hr ▸ Finset.mem_singleton_self _
  obtain ⟨hrR, hrT⟩ := Finset.mem_sdiff.mp hr0
  refine ⟨T, r, fun x hx => ((memT x).mp hx).2, fun hb => hrT ((memT _).mpr ⟨hrR,hb⟩),
    hforbid _ hrR, hno, hrT, hR.trans ?_⟩
  calc
    R = R \ T ∪ T := (Finset.sdiff_union_of_subset hT).symm
    _ = _ := by simp [hr]

variable [Fintype I] [DecidableEq I] [DecidableEq V] [Inhabited V]

omit [DecidableEq I] [DecidableEq V] in
private theorem mem_ends_iff (p : Paths V I) (x : V) :
    x ∈ p.ends ↔ ∃ t : I × Bool, endAt (p.seq t.1) t.2 = x := by
  simp only [Paths.ends, Multiset.mem_sum, Finset.mem_univ, true_and,
    Multiset.mem_add, Multiset.mem_singleton, Prod.exists, Bool.exists_bool]
  grind

omit [Inhabited V] in
/-- A shared edge in two lists of a simple edge partition must be in the same index. -/
private theorem idx_eq (p : Paths V I) (hs : p.edges.Nodup) {i j : I} {e : Sym2 V}
    (hi : e ∈ edgeBag (p.seq i)) (hj : e ∈ edgeBag (p.seq j)) : i = j := by
  by_contra h
  let f (i : I) := (edgeBag (p.seq i)).count e
  have hc := (Multiset.nodup_iff_count_le_one.mp hs) e
  simp only [Paths.edges, Multiset.count_sum'] at hc
  change ∑ k, f k ≤ 1 at hc
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg (f := f)
    (Finset.subset_univ ({i,j} : Finset I)) (by intros; omega)
  have hplus : f i + f j ≤ 1 := by simpa [h] using (hsum.trans hc)
  have h1 : 0 < f i := Multiset.count_pos.mpr hi
  have h2 : 0 < f j := Multiset.count_pos.mpr hj
  omega

variable [Fintype V]

/-- Add one missing edge, transferring one endpoint at `v` to the pivot `u`.
Here all vertices possess at least one endpoint. -/
theorem path_edge_step : EdgeStep V I := by
  classical
  intro p u v hsimple huv hmissing hends
  choose t ht using fun x => (mem_ends_iff p x).mp (hends x)
  let B (x : V) := x ≠ u ∧ u ∈ p.seq (t x).1
  let f (x : V) := neigh (p.seq (t x).1) u (t x).2
  have hinjt : Function.Injective t := by
    intro x y h
    rw [← ht x, h, ht y]
  have hbranch (x : V) (h : B x) := blocked_token h.2 (p.nodup _) (by rw [ht x]; exact h.1)
  have hinj : Set.InjOn f {x | B x} := by
    intro x hx y hy hf
    change B x at hx
    change B y at hy
    have heq : s(u,f x) = s(u,f y) := congrArg (s(u,·)) hf
    have hidx : (t x).1 = (t y).1 := idx_eq p hsimple
      (hbranch x hx).2.2 (heq ▸ (hbranch y hy).2.2)
    have heS : (t x).2 = (t y).2 := by
      by_contra hne
      have hyS : branch (p.seq (t x).1) u (t y).2 ≠ [] := hidx ▸ (hbranch y hy).1
      apply neigh_ne_other hx.2 (p.nodup _) hne (hbranch x hx).1 hyS
      simpa only [f, hidx] using hf
    exact hinjt (Prod.ext hidx heS)
  have hEdge (x : V) (hx : B x) : s(u,f x) ∈ p.edges := by
    simp only [Paths.edges, Multiset.mem_sum, Finset.mem_univ, true_and]
    exact ⟨(t x).1, (hbranch x hx).2.2⟩
  have hnot (x : V) (hx : B x) : f x ≠ v := fun h => hmissing (h ▸ hEdge x hx)
  obtain ⟨T, r, hT, hfree, hru, hno, hrT, hbal⟩ :=
    chain_finset v u huv.symm B f hinj hnot (fun x hx => (hbranch x hx).2.1)
  have hold : u ∉ p.seq (t r).1 := fun h => hfree ⟨hru,h⟩
  let M := T.image t
  have hM (z : I × Bool) (hz : z ∈ M) : u ∈ p.seq z.1 ∧ branch (p.seq z.1) u z.2 ≠ [] := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    exact ⟨(hT _ hx).2, (hbranch _ (hT _ hx)).1⟩
  obtain ⟨q, he, hh⟩ := edit_marks p u M (t r) hM hold
  -- The endpoint multiset of the selected branches is T. Their new ends
  -- are its injective image f(T); adjoining the source v shifts the sink r.
  have telesc {A : Type u} [AddCommMonoid A] (g : V → A) :
      (∑ x ∈ T, g (f x)) + g v = (∑ x ∈ T, g x) + g r := by
    have h := congrArg (fun s : Finset V => s.sum g) hbal
    rw [Finset.sum_insert hno, Finset.sum_insert hrT, Finset.sum_image
      (fun a ha b hb => hinj (hT _ ha) (hT _ hb))] at h
    simpa only [add_comm] using h
  have mf {A : Type u} [AddCommMonoid A] (g : I × Bool → A) :
      ∑ z ∈ M, g z = ∑ x ∈ T, g (t x) := Finset.sum_image (hinjt.injOn)
  simp only [mf, ht] at he hh
  have e := telesc (fun x => ({s(u,x)} : Multiset (Sym2 V)))
  have h := telesc (fun x => ({x} : Multiset V))
  refine ⟨q, ?_, ?_⟩
  · rw [add_assoc, ← e, ← add_assoc, add_right_comm] at he
    exact add_right_cancel he
  · apply add_right_cancel (b := (∑ x ∈ T, ({f x} : Multiset V)))
    rw [add_right_comm, add_assoc, h, ← add_assoc, hh, add_right_comm]

omit [Inhabited V] in
/-- The bounded-endpoint path partition theorem. -/
theorem exists_paths (G : SimpleGraph V) [Fintype G.edgeSet] :
    ∃ p : Paths V (V × Bool), p.edges = G.edgeFinset.val ∧
      ∀ [Inhabited V], ∀ x, p.ends.count x ≤ 5 :=
  exists_paths_of_addEdge_all G fun [_] => path_edge_step

end Erdos184Paths
