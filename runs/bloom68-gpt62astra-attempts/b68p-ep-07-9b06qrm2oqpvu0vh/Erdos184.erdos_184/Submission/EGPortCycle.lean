import Submission.EGBase

/-! # Long cycles in a directed path/hub incidence graph

Grow a simple directed path two vertices at a time. If the last hub has no
fresh outneighbor, close to an old path. If it can reach a fresh path but
that path has no fresh outneighbor, close to an old hub instead. Taking the
earliest possible return gives at least the minimum outdegree many *pairs*.
-/

namespace EG.Port

open Finset

variable {I V : Type*}

/-- Two equal-length nodup lists forming a directed circuit. `hubs[i]` lies
*after* `paths[i]`; the last hub joins back to the first path. -/
structure Circuit (P : Finset I) (B : Finset V) (exit : I → V → Prop) (entry : V → I → Prop) where
  paths : List I
  hubs : List V
  paths_nodup : paths.Nodup
  hubs_nodup : hubs.Nodup
  paths_mem : ∀ p ∈ paths, p ∈ P
  hubs_mem : ∀ h ∈ hubs, h ∈ B
  finish : List.Forall₂ exit paths hubs
  nextStart : List.Forall₂ entry hubs (paths.rotate 1)

theorem Circuit.length_eq {P : Finset I} {B : Finset V} {exit entry} (c : Circuit P B exit entry) :
    c.paths.length = c.hubs.length := c.finish.length_eq

/-- Widen the support or weaken the arc relations without changing either list. -/
def Circuit.mono {P Q : Finset I} {B C : Finset V} {g g' : I → V → Prop} {a a' : V → I → Prop}
    (c : Circuit Q C g a) (hp : Q ⊆ P) (hb : C ⊆ B)
    (hg : ∀ {p h}, g p h → g' p h) (ha : ∀ {h p}, a h p → a' h p) : Circuit P B g' a' :=
  { c with paths_mem := fun p h ↦ hp (c.paths_mem p h), hubs_mem := fun b h ↦ hb (c.hubs_mem b h),
           finish := c.finish.imp (fun _ _ he ↦ hg he), nextStart := c.nextStart.imp (fun _ _ he ↦ ha he) }

private def nextIndex {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def indexed {P : Finset I} {B : Finset V} {g a} {n : ℕ}
    (p : Fin n → I) (h : Fin n → V) (hp : Function.Injective p) (hh : Function.Injective h)
    (hpP : ∀ i, p i ∈ P) (hhB : ∀ i, h i ∈ B)
    (hg : ∀ i, g (p i) (h i)) (ha : ∀ i, a (h i) (p (nextIndex i))) : Circuit P B g a where
  paths := List.ofFn p
  hubs := List.ofFn h
  paths_nodup := List.nodup_ofFn.mpr hp
  hubs_nodup := List.nodup_ofFn.mpr hh
  paths_mem := by intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hpP i
  hubs_mem := by intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact hhB i
  finish := List.forall₂_of_length_eq_of_get (by simp) (by
    intro i hi _; simp only [List.get_ofFn]; exact hg ⟨i, by simpa using hi⟩)
  nextStart := List.forall₂_of_length_eq_of_get (by simp) (by
    intro i hi _
    simp only [List.get_rotate, List.get_ofFn, List.length_ofFn]
    exact ha ⟨i, by simpa using hi⟩)

/-- Only entries with indices `< n` are part of the chain. Storing total
sequences avoids casts when extending or taking a suffix. -/
private structure Chain (P : Finset I) (B : Finset V) (g : I → V → Prop) (a : V → I → Prop) (n : ℕ) where
  p : ℕ → I
  h : ℕ → V
  pin : ∀ i < n, p i ∈ P
  hin : ∀ i < n, h i ∈ B
  pInj : ∀ ⦃i j⦄, i < n → j < n → p i = p j → i = j
  hInj : ∀ ⦃i j⦄, i < n → j < n → h i = h j → i = j
  go : ∀ i < n, g (p i) (h i)
  link : ∀ i, i+1 < n → a (h i) (p (i+1))

private theorem Chain.bound {P : Finset I} {B : Finset V} {g a n} (w : Chain P B g a n) :
    n ≤ P.card := by
  simpa using card_le_card_of_injOn (s := range n) (t := P) w.p
    (fun i hi ↦ w.pin i (mem_range.mp hi))
    (fun _ hi _ hj he ↦ w.pInj (mem_range.mp hi) (mem_range.mp hj) he)

private def appendAt {T : Type*} (u : ℕ → T) (n : ℕ) (q : T) (i : ℕ) := if i < n then u i else q

private theorem appendAt_inj {T : Type*} {u : ℕ → T} {n : ℕ} {q : T}
    (hinj : ∀ ⦃i j⦄, i<n → j<n → u i = u j → i=j) (fresh : ∀ i<n, u i ≠ q)
    {i j : ℕ} (hi : i < n+1) (hj : j < n+1) (he : appendAt u n q i = appendAt u n q j) : i=j := by
  by_cases hi' : i<n <;> by_cases hj' : j<n <;> simp only [appendAt, hi', hj', if_true, if_false] at he
  · exact hinj hi' hj' he
  · exact (fresh i hi' he).elim
  · exact (fresh j hj' he.symm).elim
  · omega

private def Chain.extend {P : Finset I} {B : Finset V} {g a n} (w : Chain P B g a n)
    {q y} (hq : q ∈ P) (hy : y ∈ B) (fp : ∀ i<n, w.p i ≠ q) (fh : ∀ i<n, w.h i ≠ y)
    (ha : a (w.h (n-1)) q) (hg : g q y) : Chain P B g a (n+1) where
  p := appendAt w.p n q
  h := appendAt w.h n y
  pin i _ := by by_cases hi : i<n <;> simp [appendAt, hi, hq, w.pin]
  hin i _ := by by_cases hi : i<n <;> simp [appendAt, hi, hy, w.hin]
  pInj := fun {_ _} hi hj he ↦ appendAt_inj w.pInj fp hi hj he
  hInj := fun {_ _} hi hj he ↦ appendAt_inj w.hInj fh hi hj he
  go i _ := by by_cases hi : i<n <;> simp [appendAt, hi, hg, w.go]
  link i hi := by
    have hi' : i<n := by omega
    by_cases hs : i+1<n
    · simpa only [appendAt, if_pos hi', if_pos hs] using w.link i hs
    · simp only [appendAt, if_pos hi', if_neg hs]; rwa [show i=n-1 by omega]

/-- Among at least `t` available neighbors already used by a sequence, some
occurs at least `t` positions from the end (counting that position). -/
private theorem early {T : Type*} [DecidableEq T] (u : ℕ → T) (S : Finset T) {t n : ℕ}
    (ht : 0<t) (hS : t ≤ S.card) (hall : ∀ x ∈ S, ∃ i<n, u i = x) :
    ∃ j<n, u j ∈ S ∧ t ≤ n-j := by
  classical
  have hex : ∃ j, j<n ∧ u j ∈ S := by
    obtain ⟨x, hx⟩ := card_pos.mp (ht.trans_le hS)
    obtain ⟨j, hj, rfl⟩ := hall x hx
    exact ⟨j, hj, hx⟩
  let j := Nat.find hex
  have hj := Nat.find_spec hex
  refine ⟨j, hj.1, hj.2, ?_⟩
  have hcov : S ⊆ (Ico j n).image u := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := hall x hx
    exact mem_image.mpr ⟨i, mem_Ico.mpr ⟨Nat.find_min' hex ⟨hi, hx⟩, hi⟩, rfl⟩
  simpa using (hS.trans (card_le_card hcov)).trans card_image_le

/-- Close the suffix beginning at `j`, with `q` as its first path. In the
first stopping case `q = w.p j`; in the second it is the fresh terminal path. -/
private theorem Chain.close {P : Finset I} {B : Finset V} {g a n} (w : Chain P B g a n)
    {j : ℕ} (hj : j<n) {q : I} (hq : q ∈ P) (hg : g q (w.h j)) (ha : a (w.h (n-1)) q)
    (hf : ∀ k, j<k → k<n → w.p k ≠ q) :
    ∃ c : Circuit P B g a, c.paths.length = n-j := by
  let m := n-j
  let x := fun (i : Fin m) ↦ if i.val=0 then q else w.p (j+i.val)
  let y := fun (i : Fin m) ↦ w.h (j+i.val)
  have hi (i : Fin m) : j+i.val < n := by have hh := i.isLt; dsimp [m] at hh; omega
  have hx : Function.Injective x := by
    intro i k he; apply Fin.ext
    by_cases h₁ : i.val=0 <;> by_cases h₂ : k.val=0 <;> simp only [x, h₁, h₂, if_true, if_false] at he
    · omega
    · exact (hf _ (by omega) (hi k) he.symm).elim
    · exact (hf _ (by omega) (hi i) he).elim
    · have := w.pInj (hi i) (hi k) he; omega
  have hy : Function.Injective y := by
    intro i k he; apply Fin.ext
    have := w.hInj (hi i) (hi k) he; omega
  have hxP (i : Fin m) : x i ∈ P := by by_cases hh : i.val=0 <;> simp [x, hh, hq, w.pin _ (hi i)]
  have hyn (i : Fin m) : y i ∈ B := w.hin _ (hi i)
  have hgo (i : Fin m) : g (x i) (y i) := by
    by_cases hh : i.val=0
    · simpa [x, y, hh] using hg
    · simpa [x, y, hh] using w.go _ (hi i)
  have hback (i : Fin m) : a (y i) (x (nextIndex i)) := by
    have hv := i.isLt
    by_cases hn : i.val+1 < m
    · have hstep : j+i.val+1 < n := by dsimp [m] at hn; omega
      simpa [x, y, nextIndex, Nat.mod_eq_of_lt hn, Nat.add_assoc] using w.link (j+i.val) hstep
    · have hl : i.val+1 = m := by omega
      have hidx : j+i.val = n-1 := by dsimp [m] at hl; omega
      simpa [x, y, nextIndex, hl, hidx] using ha
  exact ⟨indexed x y hx hy hxP hyn hgo hback, List.length_ofFn⟩

private theorem grow [DecidableEq I] [DecidableEq V]
    (P : Finset I) (B : Finset V) (out : I → Finset V) (back : V → Finset I)
    (t : ℕ) (ht : 0 < t) (hout : ∀ p ∈ P, out p ⊆ B ∧ t ≤ (out p).card)
    (hback : ∀ h ∈ B, back h ⊆ P ∧ t ≤ (back h).card) {n : ℕ} (hn : 0 < n)
    (w : Chain P B (fun p h ↦ h ∈ out p) (fun h p ↦ p ∈ back h) n) :
    ∃ c : Circuit P B (fun p h ↦ h ∈ out p) (fun h p ↦ p ∈ back h), t ≤ c.paths.length := by
  classical
  let b := w.h (n-1)
  obtain ⟨hsub, hdeg⟩ := hback b (w.hin _ (by omega))
  by_cases blocked : ∀ q ∈ back b, ∃ i<n, w.p i=q
  · obtain ⟨j, hj, hjb, hlong⟩ := early w.p (back b) ht hdeg blocked
    obtain ⟨c, hc⟩ := w.close hj (w.pin _ hj) (w.go _ hj) hjb (by
      intro k hjk hkn he; have := w.pInj hkn hj he; omega)
    exact ⟨c, hc ▸ hlong⟩
  · push Not at blocked
    obtain ⟨q, hqb, fp⟩ := blocked
    have hq := hsub hqb
    obtain ⟨hsub', hdeg'⟩ := hout q hq
    by_cases stuck : ∀ y ∈ out q, ∃ i<n, w.h i=y
    · obtain ⟨j, hj, hjo, hlong⟩ := early w.h (out q) ht hdeg' stuck
      obtain ⟨c, hc⟩ := w.close hj hq hjo hqb (fun k _ hk ↦ fp k hk)
      exact ⟨c, hc ▸ hlong⟩
    · push Not at stuck
      obtain ⟨y, hy, fh⟩ := stuck
      let w' := w.extend hq (hsub' hy) fp fh hqb hy
      have hbnd := w'.bound
      exact grow P B out back t ht hout hback (n := n+1) (by omega) w'
termination_by P.card - n
decreasing_by omega

/-- A nonempty finite bipartite digraph with at least `t>0` distinct
outneighbors at every vertex contains a simple directed circuit with at
least `t` path vertices and `t` hub vertices. Opposite arcs are allowed. -/
theorem digraph_cycle [DecidableEq I] [DecidableEq V]
    (P : Finset I) (B : Finset V) (out : I → Finset V) (back : V → Finset I)
    (t : ℕ) (ht : 0 < t) (hP : P.Nonempty) (hout : ∀ p ∈ P, out p ⊆ B ∧ t ≤ (out p).card)
    (hback : ∀ h ∈ B, back h ⊆ P ∧ t ≤ (back h).card) :
    ∃ c : Circuit P B (fun p h ↦ h ∈ out p) (fun h p ↦ p ∈ back h), t ≤ c.paths.length := by
  obtain ⟨p, hp⟩ := hP
  obtain ⟨y, hy⟩ := card_pos.mp (ht.trans_le (hout p hp).2)
  apply grow P B out back t ht hout hback (n := 1) (by decide)
  exact ⟨fun _ ↦ p, fun _ ↦ y, fun _ _ ↦ hp, fun _ _ ↦ (hout p hp).1 hy,
    fun _ _ _ _ _ ↦ by omega, fun _ _ _ _ _ ↦ by omega, fun _ _ ↦ hy, fun i hi ↦ by omega⟩

end EG.Port
