import Submission.HEPaths

/-! Contiguous subpaths and a greedy lower bound for the number of ordered simple paths. -/
namespace E571.GC
open SimpleGraph Finset Function
variable {V : Type} {G : SimpleGraph V}

/-- The window of a path is a path, including at length zero. -/
theorem path_win {n : ℕ} {p : Seq V n} (hp : Path G p) (i l : ℕ) (h : i+l ≤ n) :
    Path G (win p i l h) := by
  constructor
  · intro a b he
    have eq := congrArg Fin.val (hp.1 he)
    exact Fin.ext (by change i+a.val = i+b.val at eq; omega)
  · intro a
    exact hp.2 ⟨i+a.val, by omega⟩

/-- Subwindows are windows of the original word at the sum of the offsets. -/
theorem win_win {n i j a l : ℕ} (p : Seq V n) (h : i+j ≤ n) (h' : a+l ≤ j) :
    win (win p i j h) a l h' = win p (i+a) l (by omega) := by
  funext t
  exact congrArg p (Fin.ext (Nat.add_assoc i a t.val).symm)

theorem win_all {n : ℕ} (p : Seq V n) : win p 0 n (by omega) = p := by
  funext t; simp [win]

theorem win_tail {n : ℕ} (p : Seq V (n+1)) : win p 1 n (by omega) = Fin.tail p := by
  funext t
  exact congrArg p (Fin.ext (Nat.one_add t.val))

noncomputable def paths [Fintype V] (G : SimpleGraph V) (n : ℕ) : Finset (Seq V n) :=
  open Classical in univ.filter (Path G)

@[simp] theorem mem_paths [Fintype V] {n : ℕ} {p : Seq V n} : p ∈ paths G n ↔ Path G p := by
  classical
  simp [paths]

private theorem path_cons {n : ℕ} {q : Seq V n} {x : V} (hq : Path G q)
    (hf : x ∉ Set.range q) (ha : G.Adj x (q 0)) : Path G (Fin.cons x q : Seq V (n+1)) := by
  refine ⟨Fin.cons_injective_iff.mpr ⟨hf, hq.1⟩, ?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa using ha
  | succ t => simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hq.2 t

variable [Fintype V] (G) [DecidableRel G.Adj]

/-- Every short path can be lengthened at its start in at least `d-L` ways;
we exclude all of its at most `L` previously used vertices. -/
theorem paths_lower {d L : ℕ} (hd : ∀ v, d ≤ G.degree v) (n : ℕ) (hn : n ≤ L) :
    Fintype.card V * (d-L)^n ≤ (paths G n).card := by
  classical
  induction n with
  | zero =>
    simp only [pow_zero, mul_one]
    rw [← card_univ]
    apply card_le_card_of_injOn (fun x _ ↦ x)
    · intro x _
      exact mem_paths.mpr ⟨fun a b _ ↦ Fin.ext (by omega), fun t ↦ t.elim0⟩
    · intro x _ y _ he
      exact congrFun he 0
  | succ n ih =>
    let S := paths G (n+1)
    let T := paths G n
    let tail (p : Seq V (n+1)) := win p 1 n (by omega)
    have bounds (q) (hq : q ∈ T) : d-L ≤ (S.filter fun p ↦ tail p = q).card := by
      let used := univ.image q
      let avail := G.neighborFinset (q 0) \ used
      have hu : used.card ≤ n+1 := by simpa [used] using (card_image_le (s := univ) (f := q))
      have hdeg : d ≤ avail.card + used.card := (hd (q 0)).trans
        (show (G.neighborFinset (q 0)).card ≤ _ from card_le_card_sdiff_add_card)
      apply le_trans (show d-L ≤ avail.card by omega)
      apply card_le_card_of_injOn (fun x ↦ (Fin.cons x q : Seq V (n+1)))
      · intro x hx
        obtain ⟨hx, hu⟩ := mem_sdiff.mp hx
        refine mem_filter.mpr ⟨mem_paths.mpr (path_cons (mem_paths.mp hq) ?_ ((G.mem_neighborFinset ..).mp hx).symm), ?_⟩
        · rintro ⟨i, rfl⟩
          exact hu (mem_image_of_mem _ (mem_univ i))
        · simp [tail, win_tail]
      · intro x _ y _ he
        simpa only [Fin.cons_zero] using congrFun he 0
    have ht : (S : Set (Seq V (n+1))).MapsTo tail T :=
      fun _ hp ↦ mem_paths.mpr (path_win (mem_paths.mp hp) 1 n (by omega))
    calc Fintype.card V * (d-L)^(n+1) = (Fintype.card V * (d-L)^n) * (d-L) := by
           rw [pow_succ, mul_assoc]
         _ ≤ T.card * (d-L) := Nat.mul_le_mul_right _ (ih (by omega))
         _ = ∑ _ ∈ T, (d-L) := by simp
         _ ≤ ∑ q ∈ T, (S.filter fun p ↦ tail p = q).card := sum_le_sum bounds
         _ = S.card := (card_eq_sum_card_fiberwise ht).symm

end E571.GC
