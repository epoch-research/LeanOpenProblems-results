import Submission.SparseCycles

/-!
# A balanced side from bounded circumference

Only the heavy branch of a depth-first search is needed. In the current
connected region `C` the stack starts at `w` and runs back up to the root.
In `C.erase w` take a smallest union `A` of components of size at least `q`.
If `A` has size more than `2*q`, it is connected; extend the stack into it.
Otherwise stop. An edge from `A` to an ancestor far up the stack would close
a long cycle via a path in `C`. Thus only a short interval of the stack has
to occur in both children, even when the stack itself is very long.
-/

namespace EG184.Sparse

open SimpleGraph

/-- `side` has size between `q` and `2*q`. All its external neighbours in
`S` lie in `sep`, of size at most `r`. -/
structure Separation (G : SimpleGraph ℕ) (S : Finset ℕ) (q r : ℕ) where
  side : Finset ℕ
  sep : Finset ℕ
  side_sub : side ⊆ S
  sep_sub : sep ⊆ S
  disj : Disjoint side sep
  lower : q ≤ side.card
  upper : side.card ≤ 2*q
  width : sep.card ≤ r
  boundary : ∀ ⦃x y⦄, x ∈ side → y ∈ S → G.Adj x y → y ∈ side ∨ y ∈ sep

private def ReachIn (G : SimpleGraph ℕ) (A : Finset ℕ) (x y : ℕ) : Prop :=
  ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ A

private def Joined (G : SimpleGraph ℕ) (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ReachIn G A x y

/-- Closed under neighbours relative to the current region; a union of components. -/
private def ClosedIn (G : SimpleGraph ℕ) (R A : Finset ℕ) : Prop :=
  ∀ ⦃x y⦄, x ∈ A → y ∈ R → G.Adj x y → y ∈ A

private theorem reach_step {G : SimpleGraph ℕ} {A : Finset ℕ} {x y z : ℕ}
    (h : ReachIn G A x y) (hz : z ∈ A) (hyz : G.Adj y z) : ReachIn G A x z := by
  obtain ⟨p, hp⟩ := h
  refine ⟨p.concat hyz, ?_⟩
  intro u hu
  simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hu
  exact hu.elim (hp u) (fun e => e ▸ hz)

private theorem end_mem {G : SimpleGraph ℕ} {R A : Finset ℕ} (cl : ClosedIn G R A)
    {x y : ℕ} (p : G.Walk x y) (hx : x ∈ A) (hin : ∀ z ∈ p.support, z ∈ R) : y ∈ A := by
  induction p with
  | nil => exact hx
  | cons ha p ih =>
    have h : ∀ z ∈ p.support, z ∈ R := fun z hz => hin z (List.mem_cons_of_mem _ hz)
    exact ih (cl hx (h _ p.start_mem_support) ha) h

/-- A minimal large-enough union of components is either balanced or a single
component. In the latter case two nonempty complementary component unions
would both have size strictly less than `q`. -/
private theorem block (G : SimpleGraph ℕ) (R : Finset ℕ) (q : ℕ) (hq : q ≤ R.card) :
    ∃ A ⊆ R, q ≤ A.card ∧ ClosedIn G R A ∧ (A.card ≤ 2*q ∨ Joined G A) := by
  classical
  let family := R.powerset.filter fun A => q ≤ A.card ∧ ClosedIn G R A
  have mem (A : Finset ℕ) : A ∈ family ↔ A ⊆ R ∧ q ≤ A.card ∧ ClosedIn G R A := by
    simp [family]
  obtain ⟨A, hA, hmin⟩ := family.exists_min_image Finset.card
    ⟨R, (mem R).mpr ⟨Finset.Subset.rfl, hq, fun _ _ _ hy _ => hy⟩⟩
  obtain ⟨hAR, hqA, cl⟩ := (mem A).mp hA
  refine ⟨A, hAR, hqA, cl, ?_⟩
  by_cases small : A.card ≤ 2*q
  · exact Or.inl small
  right
  intro x hx y hy
  by_contra hn
  let B := A.filter (ReachIn G A x)
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hB (z : ℕ) : z ∈ B ↔ z ∈ A ∧ ReachIn G A x z := Finset.mem_filter
  have clB : ClosedIn G R B := by
    intro u v hu hv huv
    obtain ⟨huA, hreach⟩ := (hB u).mp hu
    exact (hB v).mpr ⟨cl huA hv huv, reach_step hreach (cl huA hv huv) huv⟩
  have clD : ClosedIn G R (A \ B) := by
    intro u v hu hv huv
    obtain ⟨huA, huB⟩ := Finset.mem_sdiff.mp hu
    exact Finset.mem_sdiff.mpr ⟨cl huA hv huv, fun hvB => huB (clB hvB (hAR huA) huv.symm)⟩
  have hxB : x ∈ B := (hB x).mpr ⟨hx, .intro .nil (by simpa using hx)⟩
  have hyD : y ∈ A \ B := Finset.mem_sdiff.mpr ⟨hy, fun h => hn ((hB y).mp h).2⟩
  have posB := Finset.card_pos.mpr ⟨x, hxB⟩
  have posD := Finset.card_pos.mpr ⟨y, hyD⟩
  have total := Finset.card_sdiff_add_card_eq_card hBA
  have bounded (D : Finset ℕ) (hD : D ⊆ A) (hc : ClosedIn G R D) (hlt : D.card < A.card) :
      D.card < q := by
    by_contra! hle
    exact hlt.not_ge (hmin D <| (mem D).mpr ⟨hD.trans hAR, hle, hc⟩)
  have := bounded B hBA clB (by omega)
  have := bounded (A \ B) Finset.sdiff_subset clD (by omega)
  omega

/-- The back-edge test. The path in `C` and the stack up to the ancestor
meet only at the stack top; together with `xy` they close a simple cycle
if the ancestor is too far away. -/
private theorem near_top {G : SimpleGraph ℕ} {r : ℕ} (hs : Short G r) (hr : 2 ≤ r)
    {C : Finset ℕ} {w root x y : ℕ} (P : G.Walk w root) (hP : P.IsPath)
    (off : ∀ z ∈ P.support.tail, z ∉ C) (p : G.Walk x w) (hp : p.IsPath)
    (hin : ∀ z ∈ p.support, z ∈ C) (xy : G.Adj x y) (hy : y ∈ P.support) :
    y ∈ P.support.take r := by
  rw [List.mem_take_iff_idxOf_lt hy]
  by_contra! hfar
  let a := P.takeUntil y hy
  have ha : a.IsPath := hP.takeUntil hy
  have hlen : a.length = P.support.idxOf y := P.length_takeUntil hy
  have hyw : y ≠ w := by
    rintro rfl
    have h : P.support.idxOf y = 0 := by
      rw [← P.cons_tail_support, List.idxOf_cons_self]
    omega
  have hyC := off y ((P.mem_support_iff.mp hy).resolve_left hyw)
  have hb : (Walk.cons xy.symm p).IsPath := hp.cons (fun h => hyC (hin _ h))
  have hdis : a.support.tail.Disjoint (Walk.cons xy.symm p).support.tail := by
    apply List.disjoint_left.mpr
    intro z hz hz'
    have hzP := P.support_takeUntil_subset_support hy (List.mem_of_mem_tail hz)
    have hz_ne : z ≠ w := by
      have hn := ha.support_nodup
      rw [← a.cons_tail_support, List.nodup_cons] at hn
      rintro rfl
      exact hn.1 hz
    exact off z ((P.mem_support_iff.mp hzP).resolve_left hz_ne) (hin _ hz')
  have cyc := ha.isCycle_append hb hdis (Or.inl (by omega))
  have h := hs w _ cyc
  rw [Walk.length_append, Walk.length_cons] at h
  omega

/-- Descend the heavy branch. `P` is stored with the current vertex first. -/
private theorem descend {G : SimpleGraph ℕ} {S : Finset ℕ} {q r : ℕ}
    (hs : Short G r) (hr : 2 ≤ r) (C : Finset ℕ) (hCS : C ⊆ S)
    (big : 2*q < C.card) (conn : Joined G C) {w root : ℕ} (hw : w ∈ C)
    (P : G.Walk w root) (hP : P.IsPath) (inS : ∀ z ∈ P.support, z ∈ S)
    (off : ∀ z ∈ P.support.tail, z ∉ C)
    (bd : ∀ ⦃x y⦄, x ∈ C → y ∈ S → G.Adj x y → y ∈ C ∨ y ∈ P.support) :
    Nonempty (Separation G S q r) := by
  classical
  have hsize := Finset.card_erase_add_one hw
  obtain ⟨A, hAR, hqA, cl, alt⟩ := block G (C.erase w) q (by omega)
  have hAC : A ⊆ C := hAR.trans (Finset.erase_subset _ _)
  have not_w : w ∉ A := fun h => Finset.notMem_erase w C (hAR h)
  have dis : ∀ z ∈ A, z ∉ P.support := by
    intro z hz hzP
    rcases P.mem_support_iff.mp hzP with he | h
    · exact (Finset.mem_erase.mp (hAR hz)).1 he
    · exact off _ h (hAC hz)
  have boundary : ∀ ⦃x y⦄, x ∈ A → y ∈ S → G.Adj x y → y ∈ A ∨ y ∈ P.support := by
    intro x y hx hy xy
    rcases bd (hAC hx) hy xy with h | h
    · by_cases e : y = w
      · exact Or.inr (e ▸ P.start_mem_support)
      · exact Or.inl (cl hx (Finset.mem_erase.mpr ⟨e,h⟩) xy)
    · exact Or.inr h
  by_cases small : A.card ≤ 2*q
  · let Z := (P.support.take r).toFinset
    have sub : ∀ z ∈ Z, z ∈ P.support := fun _ hz =>
      (P.support.take_prefix r).subset (List.mem_toFinset.mp hz)
    refine ⟨⟨A, Z, hAC.trans hCS, fun z hz => inS z (sub z hz),
      Finset.disjoint_left.mpr (fun z hz hz' => dis z hz (sub z hz')), hqA, small,
      (List.toFinset_card_le _).trans (List.length_take_le _ _), ?_⟩⟩
    intro x y hx hy xy
    rcases boundary hx hy xy with h | h
    · exact Or.inl h
    · obtain ⟨p, hin⟩ := conn x (hAC hx) w hw
      exact Or.inr <| List.mem_toFinset.mpr <| near_top hs hr P hP off p.bypass p.bypass_isPath
        (fun z hz => hin z (p.support_bypass_subset_support hz)) xy h
  have hadj : ∃ v ∈ A, G.Adj w v := by
    by_contra hn
    have hc : ClosedIn G C A := by
      intro x y hx hy xy
      by_cases he : y = w
      · subst y; exact (hn ⟨x,hx,xy.symm⟩).elim
      · exact cl hx (Finset.mem_erase.mpr ⟨he,hy⟩) xy
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    obtain ⟨p,hp⟩ := conn u (hAC hu) w hw
    exact not_w (end_mem hc p hu hp)
  obtain ⟨v, hv, wv⟩ := hadj
  have hlt := (Finset.card_le_card hAR).trans_lt (Finset.card_erase_lt_of_mem hw)
  exact descend hs hr A (hAC.trans hCS) (lt_of_not_ge small) (alt.resolve_left small) hv
    (P.cons wv.symm) (hP.cons (dis v hv))
    (by intro z hz; rcases List.mem_cons.mp hz with e | h
        · exact e ▸ hCS (hAC hv)
        · exact inS z h)
    (fun z hz hA => dis z hA hz)
    (fun _ _ hx hy xy => (boundary hx hy xy).imp_right (List.mem_cons_of_mem _))
termination_by C.card

/-- A balanced side with at most `r` boundary vertices, independently of the
number of connected components or the depth of a DFS tree. -/
theorem balanced_separation {G : SimpleGraph ℕ} {S : Finset ℕ} {q r : ℕ}
    (hs : Short G r) (hr : 2 ≤ r) (hq : q ≤ S.card) : Nonempty (Separation G S q r) := by
  classical
  obtain ⟨A, hAS, hqA, cl, alt⟩ := block G S q hq
  by_cases small : A.card ≤ 2*q
  · exact ⟨⟨A, ∅, hAS, Finset.empty_subset _, by simp, hqA, small, by simp,
      fun _ _ hx hy xy => Or.inl (cl hx hy xy)⟩⟩
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  exact descend hs hr A hAS (lt_of_not_ge small) (alt.resolve_left small) hw .nil .nil
    (by simpa using hAS hw) (by simp) (fun _ _ hx hy xy => Or.inl (cl hx hy xy))

end EG184.Sparse
