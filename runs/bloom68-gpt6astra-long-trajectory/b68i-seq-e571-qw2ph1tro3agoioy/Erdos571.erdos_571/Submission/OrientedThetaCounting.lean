import Submission.OrientedThetaBasic
import Submission.OrientedThetaPruning

/-! # Elementary counts of literal ordered paths and their restrictions -/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.OrientedTheta
open SimpleGraph Finset RootedPacking StationaryTree TreeCut

variable {X Y V : Type*}

/-- Count over a finite set of labels, allowing a different bound at each label. -/
theorem card_le_sum_fibres (C : Finset X) (J : Finset Y) (f : X → Y) (b : Y → ℕ)
    (hf : ∀ x ∈ C, f x ∈ J)
    (hb : ∀ y ∈ J, (C.filter (fun x => f x = y)).card ≤ b y) :
    C.card ≤ ∑ y ∈ J, b y := by
  rw [← sum_fibre_card f hf]
  exact sum_le_sum hb

theorem card_le_mul_fibres (C : Finset X) (J : Finset Y) (f : X → Y) (b : ℕ)
    (hf : ∀ x ∈ C, f x ∈ J)
    (hb : ∀ y ∈ J, (C.filter (fun x => f x = y)).card ≤ b) :
    C.card ≤ J.card*b := by
  simpa using card_le_sum_fibres C J f (fun _ => b) hf hb

namespace Path
variable {G : SimpleGraph V} {n k r : ℕ}

theorem subpath_comp (p : Path G n) (k r : ℕ) (h : r+k ≤ n)
    (j s : ℕ) (hs : s+j ≤ k) :
    (p.subpath k r h).subpath j s hs = p.subpath j (r+s) (by omega) := by
  ext i
  apply congrArg p
  apply Fin.ext
  change r+(s+i.val) = r+s+i.val
  omega

theorem subpath_first (p : Path G n) (k r : ℕ) (h : r+k ≤ n) :
    (p.subpath k r h).first = p ⟨r,by omega⟩ := by
  apply congrArg p
  apply Fin.ext
  simp

theorem subpath_last (p : Path G n) (k r : ℕ) (h : r+k ≤ n) :
    (p.subpath k r h).last = p ⟨r+k,by omega⟩ := rfl

/-- A path is determined by its two contiguous pieces, overlapping at the split. -/
theorem split_injective (k : ℕ) (hk : k ≤ n) :
    Function.Injective (fun p : Path G n =>
      (p.subpath k 0 (by omega),p.subpath (n-k) k (by omega))) := by
  intro p q he
  apply Copy.ext
  intro i
  by_cases hi : i.val ≤ k
  · have h := congrArg (fun e : Path G k => e ⟨i.val,by omega⟩) (Prod.mk.inj he).1
    simpa only [subpath_apply,Nat.zero_add] using h
  · have hi' : i.val-k < n-k+1 := by have := i.isLt; omega
    have h := congrArg (fun e : Path G (n-k) => e ⟨i.val-k,hi'⟩) (Prod.mk.inj he).2
    have hk' : k+(i.val-k) = i.val := by omega
    simpa only [subpath_apply,hk'] using h

/-- Only the erased first coordinate is needed in addition to the suffix. -/
theorem first_suffix_injective (n : ℕ) :
    Function.Injective (fun p : Path G (n+1) =>
      (p.first,p.subpath n 1 (by omega))) := by
  intro p q he
  apply Copy.ext
  intro i
  by_cases hi : i.val = 0
  · have hi' : i = 0 := Fin.ext hi
    subst i
    exact (Prod.mk.inj he).1
  · have hj : i.val-1 < n+1 := by have := i.isLt; omega
    have h := congrArg (fun e : Path G n => e ⟨i.val-1,hj⟩) (Prod.mk.inj he).2
    have hh : 1+(i.val-1) = i.val := by omega
    simpa only [subpath_apply,hh] using h

theorem prefix_last_injective (n : ℕ) :
    Function.Injective (fun p : Path G (n+1) =>
      (p.subpath n 0 (by omega),p.last)) := by
  intro p q he
  apply Copy.ext
  intro i
  by_cases hi : i.val = n+1
  · have hi' : i = Fin.last (n+1) := Fin.ext hi
    subst i
    exact (Prod.mk.inj he).2
  · have hj : i.val < n+1 := by have := i.isLt; omega
    have h := congrArg (fun e : Path G n => e ⟨i.val,hj⟩) (Prod.mk.inj he).1
    simpa only [subpath_apply,Nat.zero_add] using h

end Path

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- All length-n paths with their first vertex specified. -/
def starting (n : ℕ) (x : V) : Finset (Path G n) := univ.filter (fun p => p.first = x)

@[simp] theorem mem_starting (n : ℕ) (x : V) (p : Path G n) :
    p ∈ starting G n x ↔ p.first = x := by simp [starting]

/-- Single-coordinate extension bound; no injectivity independence is used. -/
theorem suffix_fibre_le (n : ℕ) (C : Finset (Path G (n+1))) (r : Path G n) :
    (C.filter (fun p => p.subpath n 1 (by omega) = r)).card ≤ G.degree r.first := by
  let D := C.filter (fun p => p.subpath n 1 (by omega) = r)
  apply le_trans (card_le_card_of_injOn (fun p : Path G (n+1) => p.first)
    (s := D) (t := G.neighborFinset r.first) ?_ ?_) (G.card_neighborFinset_eq_degree _).le
  · intro p hp
    have hr := (mem_filter.mp hp).2
    have he := congrArg (fun q : Path G n => q.first) hr
    have hadj := p.toHom.map_rel (show (pathGraph (n+2)).Adj 0 ⟨1,by omega⟩ by
      rw [pathGraph_adj]; exact Or.inl rfl)
    apply (G.mem_neighborFinset _ _).mpr
    change G.Adj r.first p.first
    rw [← he]
    exact hadj.symm
  · intro p hp q hq he
    apply Path.first_suffix_injective n
    exact Prod.ext he ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)

theorem prefix_fibre_le (n : ℕ) (C : Finset (Path G (n+1))) (r : Path G n) :
    (C.filter (fun p => p.subpath n 0 (by omega) = r)).card ≤ G.degree r.last := by
  let D := C.filter (fun p => p.subpath n 0 (by omega) = r)
  apply le_trans (card_le_card_of_injOn (fun p : Path G (n+1) => p.last)
    (s := D) (t := G.neighborFinset r.last) ?_ ?_) (G.card_neighborFinset_eq_degree _).le
  · intro p hp
    have hr := (mem_filter.mp hp).2
    have he := congrArg (fun q : Path G n => q.last) hr
    have hadj := p.toHom.map_rel (show (pathGraph (n+2)).Adj ⟨n,by omega⟩ (Fin.last (n+1)) by
      rw [pathGraph_adj]; exact Or.inl rfl)
    apply (G.mem_neighborFinset _ _).mpr
    change G.Adj r.last p.last
    rw [← he]
    simpa only [Path.subpath_last,Nat.zero_add,Copy.toHom_apply,Path.last] using hadj
  · intro p hp q hq he
    apply Path.prefix_last_injective n
    exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) he

/-- Maximum degree bounds all rooted path choices, including n=0. -/
theorem starting_card_le (b : ℕ) (hb : ∀ v, G.degree v ≤ b) (n : ℕ) (x : V) :
    (starting G n x).card ≤ b^n := by
  induction n generalizing x with
  | zero =>
    have hs : (starting G 0 x).card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      apply Copy.ext
      intro i
      have hi : i = 0 := Fin.ext (by have := i.isLt; change i.val = 0; omega)
      subst i
      exact (mem_starting G _ _ _).mp hp |>.trans ((mem_starting G _ _ _).mp hq).symm
    simpa using hs
  | succ n ih =>
    let C := starting G (n+1) x
    have hm : ∀ p ∈ C, p.subpath n 1 (by omega) ∈
        (G.neighborFinset x).biUnion (starting G n) := by
      intro p hp
      have hp0 := (mem_starting G _ _ _).mp hp
      have he : G.Adj x (p.subpath n 1 (by omega)).first := by
        rw [← hp0]
        exact p.toHom.map_rel (show (pathGraph (n+2)).Adj 0 ⟨1,by omega⟩ by
          rw [pathGraph_adj]; exact Or.inl rfl)
      exact mem_biUnion.mpr ⟨_,(G.mem_neighborFinset _ _).mpr he,(mem_starting G _ _ _).mpr rfl⟩
    have hi : Set.InjOn (fun p : Path G (n+1) => p.subpath n 1 (by omega)) (C : Set _) := by
      intro p hp q hq he
      apply Path.first_suffix_injective n
      exact Prod.ext (((mem_starting G _ _ _).mp hp).trans ((mem_starting G _ _ _).mp hq).symm) he
    calc
      C.card ≤ ((G.neighborFinset x).biUnion (starting G n)).card :=
        card_le_card_of_injOn _ hm hi
      _ ≤ ∑ y ∈ G.neighborFinset x, (starting G n y).card := card_biUnion_le
      _ ≤ ∑ _y ∈ G.neighborFinset x, b^n := sum_le_sum (fun y _ => ih y)
      _ = G.degree x * b^n := by simp
      _ ≤ b*b^n := Nat.mul_le_mul_right _ (hb x)
      _ = b^(n+1) := by rw [pow_succ]; exact Nat.mul_comm _ _

theorem path_card_le (b : ℕ) (hb : ∀ v, G.degree v ≤ b) (n : ℕ) :
    Fintype.card (Path G n) ≤ Fintype.card V * b^n := by
  have h := card_le_mul_fibres (univ : Finset (Path G n)) (univ : Finset V)
    Path.first (b^n) (fun _ _ => mem_univ _) (fun x _ => starting_card_le G b hb n x)
  simpa only [card_univ] using h

/-- Arbitrary contiguous restriction: at most b^(n-k) full paths have one
specified k-edge segment in one specified position. -/
theorem restriction_fibre_le (b : ℕ) (hb : ∀ v, G.degree v ≤ b)
    (n k r : ℕ) (hr : r+k ≤ n) (C : Finset (Path G n)) (q : Path G k) :
    (C.filter (fun p => p.subpath k r hr = q)).card ≤ b^(n-k) := by
  induction n generalizing k r with
  | zero =>
    have hk : k = 0 := by omega
    have hrr : r = 0 := by omega
    subst k r
    have hs : (C.filter (fun p => p.subpath 0 0 hr = q)).card ≤ 1 := by
      apply card_le_one.mpr
      intro p hp s hs
      have h1 := (mem_filter.mp hp).2
      have h2 := (mem_filter.mp hs).2
      simpa only [Path.subpath_self] using h1.trans h2.symm
    simpa using hs
  | succ n ih =>
    by_cases he : k = n+1
    · have hrr : r = 0 := by omega
      subst k r
      have hs : (C.filter (fun p => p.subpath (n+1) 0 hr = q)).card ≤ 1 := by
        apply card_le_one.mpr
        intro p hp s hs
        have h1 := (mem_filter.mp hp).2
        have h2 := (mem_filter.mp hs).2
        simpa only [Path.subpath_self] using h1.trans h2.symm
      simpa using hs
    · have hk : k ≤ n := by omega
      let D := C.filter (fun p => p.subpath k r hr = q)
      by_cases h0 : r = 0
      · subst r
        let J := (univ : Finset (Path G n)).filter (fun p => p.subpath k 0 (by omega) = q)
        have hmap : ∀ p ∈ D, p.subpath n 0 (by omega) ∈ J := by
          intro p hp
          simp only [J,mem_filter,mem_univ,true_and,Path.subpath_comp,Nat.zero_add]
          exact (mem_filter.mp hp).2
        have hcount := card_le_mul_fibres D J (fun p => p.subpath n 0 (by omega)) b hmap
          (fun z _ => by
            convert (prefix_fibre_le G n D z).trans (hb _) using 1
            · rfl
            · congr 1
              ext p
              simp only [mem_filter])
        have hj : J.card ≤ b^(n-k) := ih k 0 (by omega) univ q
        have heq : n+1-k = (n-k)+1 := by omega
        calc
          D.card ≤ J.card*b := hcount
          _ ≤ b^(n-k)*b := Nat.mul_le_mul_right b hj
          _ = b^(n+1-k) := by rw [heq,pow_succ]
      · let J := (univ : Finset (Path G n)).filter (fun p => p.subpath k (r-1) (by omega) = q)
        have hmap : ∀ p ∈ D, p.subpath n 1 (by omega) ∈ J := by
          intro p hp
          simp only [J,mem_filter,mem_univ,true_and,Path.subpath_comp]
          have hh : 1+(r-1) = r := by omega
          simpa only [hh] using (mem_filter.mp hp).2
        have hcount := card_le_mul_fibres D J (fun p => p.subpath n 1 (by omega)) b hmap
          (fun z _ => by
            convert (suffix_fibre_le G n D z).trans (hb _) using 1
            · rfl
            · congr 1
              ext p
              simp only [mem_filter])
        have hj : J.card ≤ b^(n-k) := ih k (r-1) (by omega) univ q
        have heq : n+1-k = (n-k)+1 := by omega
        calc
          D.card ≤ J.card*b := hcount
          _ ≤ b^(n-k)*b := Nat.mul_le_mul_right b hj
          _ = b^(n+1-k) := by rw [heq,pow_succ]

end Erdos571.OrientedTheta
