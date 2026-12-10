import Submission.SmallGeometry

/-! Geometric lemmas for the spiral/fan reduction. No certificate data here. -/
set_option autoImplicit true

open EuclideanGeometry Erdos107.Small
namespace Hexshort

/-- `a,o` is an oriented support edge. The later rays at `o` form a transitive order. -/
theorem support_trans {a o x y z : ℝ²} (hx : 0 < turn a o x) (hy : 0 < turn a o y)
    (hz : 0 < turn a o z) (hxy : 0 < turn o x y) (hyz : 0 < turn o y z) : 0 < turn o x z := by
  have h : turn a o y * turn o x z = turn a o x * turn o y z + turn a o z * turn o x y := by
    unfold turn area; ring
  exact (mul_pos_iff_of_pos_left hy).mp (h ▸ add_pos (mul_pos hx hyz) (mul_pos hz hxy))

/-- The determinant identity for the six-literal clauses. -/
theorem pluecker (o a b c d : ℝ²) :
    turn o a b * turn o c d - turn o a c * turn o b d + turn o a d * turn o b c = 0 := by
  unfold turn area; ring

/-- Packet propagation in a positive radial chart, without constructing the chart. -/
theorem join_next {o a b c d : ℝ²} (hab : 0 < turn o a b) (hac : 0 < turn o a c)
    (hbc : 0 < turn o b c) (hbd : 0 < turn o b d) (hcd : 0 < turn o c d)
    (h₁ : 0 < turn a b c) (h₂ : 0 < turn b c d) : 0 < turn a b d ∧ 0 < turn a c d := by
  have h : turn o b c * turn a b d = turn o b d * turn a b c + turn o a b * turn b c d := by
    unfold turn area; ring
  have h' : turn o b c * turn a c d = turn o a c * turn b c d + turn o c d * turn a b c := by
    unfold turn area; ring
  exact ⟨(mul_pos_iff_of_pos_left hbc).mp (h ▸ add_pos (mul_pos hbd h₁) (mul_pos hab h₂)),
    (mul_pos_iff_of_pos_left hbc).mp (h' ▸ add_pos (mul_pos hac h₂) (mul_pos hcd h₁))⟩

/-- A positive fan's local turns imply *every* triple of the chain is positive. -/
theorem fan_triple {m : ℕ} (o : ℝ²) (v : Fin (m+2) → ℝ²)
    (angle : ∀ i j, i < j → 0 < turn o (v i) (v j))
    (step : ∀ t : Fin m, 0 < turn (v t.castSucc.castSucc) (v t.succ.castSucc) (v t.succ.succ))
    (i j l : Fin (m+2)) (hij : i < j) (hjl : j < l) : 0 < turn (v i) (v j) (v l) := by
  by_cases h : i.val + 1 < j.val
  · let t : Fin (m+2) := ⟨i.val+1, by omega⟩
    have hit : i < t := Nat.lt_succ_self _
    have htj : t < j := h
    exact (join_next (angle _ _ hit) (angle _ _ hij) (angle _ _ htj)
      (angle _ _ (htj.trans hjl)) (angle _ _ hjl)
      (fan_triple o v angle step i t j hit htj) (fan_triple o v angle step t j l htj hjl)).2
  by_cases h' : j.val + 1 < l.val
  · let t : Fin (m+2) := ⟨j.val+1, by omega⟩
    have hjt : j < t := Nat.lt_succ_self _
    have htl : t < l := h'
    exact (join_next (angle _ _ hij) (angle _ _ (hij.trans hjt)) (angle _ _ hjt)
      (angle _ _ hjl) (angle _ _ htl)
      (fan_triple o v angle step i j t hij hjt) (fan_triple o v angle step j t l hjt htl)).1
  let t : Fin m := ⟨i.val, by omega⟩
  have ej : t.succ.castSucc = j := Fin.ext (by change i.val+1 = j.val; omega)
  have el : t.succ.succ = l := Fin.ext (by change i.val+1+1 = l.val; omega)
  simpa only [show t.castSucc.castSucc = i from rfl, ej, el] using step t
termination_by l.val - i.val
decreasing_by all_goals omega

/-- The fan plus its anchor is an ordinary convex polygon in the *original* plane. -/
theorem fan_ngon {m : ℕ} {P : Set ℝ²} (o : ℝ²) (v : Fin (m+2) → ℝ²)
    (ho : o ∈ P) (hm : ∀ i, v i ∈ P)
    (angle : ∀ i j, i < j → 0 < turn o (v i) (v j))
    (step : ∀ t : Fin m, 0 < turn (v t.castSucc.castSucc) (v t.succ.castSucc) (v t.succ.succ)) :
    HasConvexNGon (m+3) P := by
  let q : Fin (m+3) → ℝ² := Fin.cons o v
  have pos (i j l : Fin (m+3)) (hij : i < j) (hjl : j < l) : 0 < turn (q i) (q j) (q l) := by
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr ((Fin.zero_le i).trans_lt hij).ne'
    obtain ⟨l,rfl⟩ := Fin.exists_succ_eq.mpr ((Fin.zero_le _).trans_lt hjl).ne'
    cases i using Fin.cases with
    | zero => exact angle j l (Fin.succ_lt_succ_iff.mp hjl)
    | succ i => exact fan_triple o v angle step i j l (Fin.succ_lt_succ_iff.mp hij) (Fin.succ_lt_succ_iff.mp hjl)
  have distinct {i j : Fin (m+3)} (h : i < j) : q i ≠ q j := by
    intro e
    let i0 : Fin (m+3) := 0
    let i1 : Fin (m+3) := ⟨1, by omega⟩
    let i2 : Fin (m+3) := ⟨2, by omega⟩
    have z (a b : ℝ²) : turn a a b = 0 ∧ turn a b a = 0 ∧ turn b a a = 0 := by
      simp [turn, area]
    by_cases h0 : 0 < i.val
    · have p := pos i0 i j (show i0 < i from h0) h
      rw [e,(z ..).2.2] at p; exact p.false
    by_cases h1 : 1 < j.val
    · have p := pos i i1 j (by change i.val < 1; omega) (show i1 < j from h1)
      rw [e,(z ..).2.1] at p; exact p.false
    · have p := pos i j i2 h (by change j.val < 2; omega)
      rw [e,(z ..).1] at p; exact p.false
  have inj : Function.Injective q := fun i j e => by
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (distinct h e)
    · exact h
    · exact False.elim (distinct h e.symm)
  exact ngon_of_cycle (by omega) ⟨q,inj⟩ (Fin.cases ho hm) pos

/-- A minimum of a finite nonempty strict total relation (only need comparability
and transitivity on the finite set, not a global linear order instance). -/
private theorem first_of_trans {α : Type*} [DecidableEq α] (r : α → α → Prop) (s : Finset α)
    (ne : s.Nonempty) (cmp : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r x y ∨ r y x)
    (tr : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, r x y → r y z → r x z) :
    ∃ q ∈ s, ∀ x ∈ s, x ≠ q → r q x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at ne
  | @insert a s has ih =>
    by_cases hs : s.Nonempty
    · have sub := Finset.subset_insert a s
      obtain ⟨b,hb,hmin⟩ := ih hs (fun x hx y hy => cmp x (sub hx) y (sub hy))
        (fun x hx y hy z hz => tr x (sub hx) y (sub hy) z (sub hz))
      have ha := Finset.mem_insert_self a s
      rcases cmp a ha b (sub hb) (fun e => has (e ▸ hb)) with h|h
      · refine ⟨a,ha,fun x hx hxa => ?_⟩
        by_cases eq : x = b
        · simpa [eq] using h
        · exact tr a ha b (sub hb) x hx h (hmin x ((Finset.mem_insert.mp hx).resolve_left hxa) eq)
      · refine ⟨b,sub hb,fun x hx hxb => ?_⟩
        rcases Finset.mem_insert.mp hx with rfl|hx
        · exact h
        · exact hmin x hx hxb
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-- `Spiral p L` stores exactly the support units and angular transitivity at
*each suffix*, including the initial one. `p` need not have any initial order. -/
def Supports {α : Type*} (p : α → ℝ²) (o : α) : List α → Prop
  | [] => True
  | q :: s => ∀ x ∈ s, 0 < turn (p o) (p q) (p x)

inductive Spiral {α : Type*} (p : α → ℝ²) : List α → Prop where
  | nil : Spiral p []
  | cons (o : α) (l : List α) (edge : Supports p o l)
      (angle : ∀ x ∈ l, ∀ y ∈ l, ∀ z ∈ l,
        0 < turn (p o) (p x) (p y) → 0 < turn (p o) (p y) (p z) → 0 < turn (p o) (p x) (p z))
      (rest : Spiral p l) : Spiral p (o :: l)

private theorem peel {α : Type*} [DecidableEq α] (p : α → ℝ²)
    (nz : ∀ a b c, a ≠ b → b ≠ c → a ≠ c → turn (p a) (p b) (p c) ≠ 0)
    (o : α) (s : Finset α) (ho : o ∉ s)
    (tr : ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s,
      0 < turn (p o) (p x) (p y) → 0 < turn (p o) (p y) (p z) → 0 < turn (p o) (p x) (p z)) :
    ∃ l : List α, l.Nodup ∧ l.toFinset = s ∧ Spiral p (o :: l) := by
  classical
  by_cases hs : s.Nonempty
  · have cmp (x) (hx : x ∈ s) (y) (hy : y ∈ s) (e : x ≠ y) :
        0 < turn (p o) (p x) (p y) ∨ 0 < turn (p o) (p y) (p x) := by
      rw [turn_swap (p o) (p x) (p y), neg_pos]
      exact (lt_or_gt_of_ne (nz o x y (fun h => ho (h ▸ hx)) e (fun h => ho (h ▸ hy)))).symm
    obtain ⟨q,hq,he⟩ := first_of_trans _ s hs cmp tr
    have pos (x) (hx : x ∈ s.erase q) := he x (Finset.mem_erase.mp hx).2 (Finset.mem_erase.mp hx).1
    obtain ⟨l,nd,mem,rest⟩ := peel p nz q (s.erase q) (by simp)
      (fun x hx y hy z hz => support_trans (pos x hx) (pos y hy) (pos z hz))
    have res : (q::l).toFinset = s := by simp [mem, Finset.insert_erase hq]
    have sub {x} (h : x ∈ q::l) : x ∈ s := by simpa [← res] using h
    refine ⟨q::l, List.nodup_cons.mpr ⟨?_,nd⟩,res,.cons _ _ ?_ ?_ rest⟩
    · intro h; have : q ∈ l.toFinset := List.mem_toFinset.mpr h
      rw [mem] at this; exact Finset.notMem_erase _ _ this
    · exact fun x hx => pos x (mem ▸ List.mem_toFinset.mpr hx)
    · exact fun x hx y hy z hz => tr x (sub hx) y (sub hy) z (sub hz)
  · have h := Finset.not_nonempty_iff_eq_empty.mp hs
    exact ⟨[], by simp, by simp [h], .cons _ _ trivial (by simp) .nil⟩
termination_by s.card
decreasing_by exact Finset.card_erase_lt_of_mem hq

private theorem nz_permute {α : Type*} [LinearOrder α] (p : α → ℝ²)
    (h : ∀ i j k, i < j → j < k → turn (p i) (p j) (p k) ≠ 0)
    (a b c : α) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) : turn (p a) (p b) (p c) ≠ 0 := by
  rcases lt_or_gt_of_ne hab with ab|ba <;> rcases lt_or_gt_of_ne hbc with bc|cb
  · exact h _ _ _ ab bc
  · rcases lt_or_gt_of_ne hac with ac|ca
    · rw [turn_swap]; exact neg_ne_zero.mpr (h _ _ _ ac cb)
    · rw [turn_cycle (p c) (p a) (p b)]; exact h _ _ _ ca ab
  · rcases lt_or_gt_of_ne hac with ac|ca
    · rw [← turn_cycle (p a) (p b) (p c), turn_swap]; exact neg_ne_zero.mpr (h _ _ _ ba ac)
    · rw [← turn_cycle (p a) (p b) (p c)]; exact h _ _ _ bc ca
  · rw [turn_cycle (p c) (p a) (p b), turn_swap]; exact neg_ne_zero.mpr (h _ _ _ cb ba)

/-- Every general-position finite set has a permutation with support edges and
linear angular comparisons at every pivot. `L` is a permutation of all labels. -/
theorem spiral_enumerate {N : ℕ} {P : Finset ℝ²} (hc : P.card = N+1) (hg : NonTrilinear (P : Set ℝ²)) :
    ∃ (p : Fin (N+1) ↪ ℝ²) (L : List (Fin (N+1))), (∀ i, p i ∈ P) ∧
      (∀ a b c, a ≠ b → b ≠ c → a ≠ c → turn (p a) (p b) (p c) ≠ 0) ∧
      L.Nodup ∧ L.toFinset = Finset.univ ∧ Spiral p L := by
  classical
  obtain ⟨p,hm,hz,ha,-⟩ := enumerate hc hg
  let s : Finset (Fin (N+1)) := Finset.univ.erase 0
  have cmp (x) (hx : x ∈ s) (y) (hy : y ∈ s) : 0 < turn (p 0) (p x) (p y) ↔ x < y := by
    obtain ⟨i,rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hx).1
    obtain ⟨j,rfl⟩ := Fin.exists_succ_eq.mpr (Finset.mem_erase.mp hy).1
    rw [Fin.succ_lt_succ_iff]
    refine ⟨fun h => ?_, fun h => ha i j h⟩
    rcases lt_trichotomy i j with h'|rfl|h'
    · exact h'
    · simp [turn, area] at h
    · rw [turn_swap] at h; linarith [ha j i h']
  obtain ⟨l,nd,eq,ord⟩ := peel p (nz_permute p hz) 0 s (by simp [s])
    (fun x hx y hy z hz hxy hyz => (cmp x hx z hz).mpr (((cmp x hx y hy).mp hxy).trans ((cmp y hy z hz).mp hyz)))
  refine ⟨p,0::l,hm,nz_permute p hz,List.nodup_cons.mpr ⟨?_,nd⟩,?_,ord⟩
  · intro h
    have : 0 ∈ l.toFinset := List.mem_toFinset.mpr h
    simp [eq,s] at this
  · simp [eq,s]

end Hexshort
