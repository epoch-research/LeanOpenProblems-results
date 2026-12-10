import Submission.PortTopo

/-! # Exposing a path between consecutive marks

All indexing in a `Chain` is by edge distance from its first vertex. Only the indices up to its
length are consulted. We use the same free-run argument on these indices and on main indices.
-/

namespace Erdos571.Cat.Mask
open SimpleGraph Finset Erdos571.Port

variable {X : Type*}

/-- The path alternative in `Port.System.expose`. -/
def PathIn (T : SimpleGraph X) (B : Port.Part X) (M : Finset X) (k : ℕ) : Prop :=
  ∃ Q : Port.Part X, Q.verts ⊆ B.verts ∧ Q.verts.Nonempty ∧
    (∀ x ∈ Q.verts, x ∈ M ↔ x ∈ Q.roots) ∧
    ∃ j, 2 ≤ j ∧ j ≤ k ∧ Nonempty (PathCert T Q j)

/-- A maximal nonempty consecutive run of indices not satisfying `P`, in `[l,u]`. -/
structure FreeRun (P : ℕ → Prop) (l u a b : ℕ) : Prop where
  lo : l ≤ a
  ordered : a ≤ b
  hi : b ≤ u
  free : ∀ i, a ≤ i → i ≤ b → ¬P i
  before : l < a → P (a-1)
  after : b < u → P (b+1)

/-- Extend a free site both ways until the boundary or the first marked neighbor. -/
theorem exists_freeRun (P : ℕ → Prop) {l u i : ℕ} (hli : l ≤ i) (hiu : i ≤ u) (hi : ¬P i) :
    ∃ a b, a ≤ i ∧ i ≤ b ∧ FreeRun P l u a b := by
  classical
  let A (a : ℕ) := l ≤ a ∧ a ≤ i ∧ ∀ x, a ≤ x → x ≤ i → ¬P x
  let D (b : ℕ) := ∀ x, i ≤ x → x ≤ b → ¬P x
  have hD : D i := by
    intro x hx hx'
    simpa [le_antisymm hx' hx] using hi
  have hA : ∃ a, A a := ⟨i, hli, le_rfl, hD⟩
  let a := Nat.find hA
  let b := Nat.findGreatest D u
  obtain ⟨hla, hai, hfA⟩ : A a := Nat.find_spec hA
  have hib : i ≤ b := Nat.le_findGreatest hiu hD
  have hbu : b ≤ u := Nat.findGreatest_le u
  have hfD : D b := Nat.findGreatest_spec hiu hD
  refine ⟨a, b, hai, hib, hla, hai.trans hib, hbu, ?_, ?_, ?_⟩
  · intro x hax hxb
    by_cases le : x ≤ i
    · exact hfA x hax le
    · exact hfD x (by omega) hxb
  · intro hla'
    by_contra hp
    have prev : A (a-1) := by
      refine ⟨by omega, by omega, ?_⟩
      intro x hx hxi
      by_cases hax : a ≤ x
      · exact hfA x hax hxi
      · rwa [show x = a-1 by omega]
    have : a ≤ a-1 := Nat.find_min' hA prev
    omega
  · intro hbu'
    by_contra hp
    have next : D (b+1) := by
      intro x hix hxb
      by_cases hb : x ≤ b
      · exact hfD x hix hb
      · rwa [show x = b+1 by omega]
    have : b+1 ≤ b := Nat.le_findGreatest hbu' next
    omega

/-- A sequence of distinct consecutive vertices of `B`, indexed inclusively from `0` to `m`. -/
structure Chain (T : SimpleGraph X) (B : Port.Part X) (m : ℕ) (f : ℕ → X) : Prop where
  inj : ∀ ⦃i j⦄, i ≤ m → j ≤ m → f i = f j → i = j
  step : ∀ i, i < m → T.Adj (f i) (f (i+1))
  mem : ∀ i, i ≤ m → f i ∈ B.verts

namespace Chain
variable {T : SimpleGraph X} {B : Port.Part X} {M : Finset X} {m k : ℕ} {f : ℕ → X}

/-- Assemble a `PathCert` for the span `s,...,s+j`. Its vertex set is the injective image of
`Fin (j+1)`, and its root set consists exactly of the first and last image points. -/
private lemma span (C : Chain T B m f) {s j : ℕ} (hsj : s+j ≤ m) (hj : 2 ≤ j) (hjk : j ≤ k)
    (marks : ∀ t, t ≤ j → (f (s+t) ∈ M ↔ t = 0 ∨ t = j)) : PathIn T B M k := by
  classical
  let e : Fin (j+1) ↪ X := ⟨fun t ↦ f (s+t.val), by
    intro t w h
    have ht := t.isLt
    have hw := w.isLt
    exact Fin.ext (Nat.add_left_cancel (C.inj (i := s+t.val) (j := s+w.val)
      (by omega) (by omega) h))⟩
  let Q : Port.Part X := ⟨univ.map e, {e 0, e (Fin.last j)}⟩
  have ev (i : Fin (j+1)) : e i ∈ Q.verts := mem_map.mpr ⟨i, mem_univ _, rfl⟩
  have roots (i : Fin (j+1)) : e i ∈ Q.roots ↔ i = 0 ∨ i = Fin.last j := by simp [Q]
  let seq : Fin (j+1) ≃ Q.verts := Equiv.ofBijective (fun i ↦ ⟨e i, ev i⟩)
    ⟨fun _ _ h ↦ e.injective (congrArg Subtype.val h), fun x ↦ by
      obtain ⟨i, _, hi⟩ := mem_map.mp x.prop
      exact ⟨i, Subtype.ext hi⟩⟩
  refine ⟨Q, ?_, ⟨_, ev 0⟩, ?_, j, hj, hjk, ⟨⟨seq, ?_, roots⟩⟩⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact C.mem _ (by have := i.isLt; omega)
  · intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    rw [roots, Fin.ext_iff, Fin.ext_iff (a := i) (b := Fin.last j)]
    exact marks i.val (Nat.le_of_lt_succ i.isLt)
  · intro i
    change T.Adj (f (s+i.val)) (f (s+(i.val+1)))
    rw [← Nat.add_assoc]
    exact C.step _ (by have := i.isLt; omega)

/-- If both ends are marked and a site is free, the marks flanking its maximal free run give a
segment of at least two edges and at most `m`. -/
theorem path_of_hole (C : Chain T B m f) (hm : m ≤ k) (h₀ : f 0 ∈ M) (h₁ : f m ∈ M)
    {i : ℕ} (hi : i ≤ m) (hole : f i ∉ M) : PathIn T B M k := by
  obtain ⟨a, b, _, _, r⟩ := exists_freeRun (fun t ↦ f t ∈ M) (Nat.zero_le i) hi hole
  have ha : 0 < a := by by_contra! h; exact r.free 0 h b.zero_le h₀
  have hb : b < m := by by_contra! h; exact r.free m (r.ordered.trans r.hi) h h₁
  have hab := r.ordered
  let s := a-1
  let j := b+1-s
  have hs : s+1 = a := by dsimp [s]; omega
  have hsj : s+j = b+1 := by dsimp [j]; omega
  refine C.span (s := s) (j := j) (by omega) (by omega) (by omega) ?_
  intro t ht
  constructor
  · intro hM
    by_contra! h
    exact r.free (s+t) (by omega) (by omega) hM
  · rintro (rfl | rfl)
    · simpa only [Nat.add_zero, s] using r.before ha
    · rw [hsj]; exact r.after hb

/-- Reverse a chain within its inclusive index bounds. -/
theorem reverse (C : Chain T B m f) : Chain T B m (fun i ↦ f (m-i)) := by
  constructor
  · intro i j hi hj h
    have := C.inj (i := m-i) (j := m-j) (by omega) (by omega) h
    omega
  · intro i hi
    rw [show m-i = m-(i+1)+1 by omega]
    exact (C.step _ (by omega)).symm
  · exact fun i _ ↦ C.mem _ (Nat.sub_le _ _)

/-- Prepend a fresh anchor to the prefix ending at `d`. -/
private lemma prepend (C : Chain T B m f) {z : X} {d : ℕ} (hd : d ≤ m) (hz : z ∈ B.verts)
    (edge : T.Adj z (f 0)) (fresh : ∀ i, i ≤ d → f i ≠ z) :
    Chain T B (d+1) (fun t ↦ Nat.casesOn t z f) := by
  constructor
  · intro i j hi hj h
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j => exact False.elim (fresh j (by omega) h.symm)
    | succ i =>
      cases j with
      | zero => exact False.elim (fresh i (by omega) h)
      | succ j => exact congrArg Nat.succ (C.inj (by omega) (by omega) h)
  · intro i hi
    cases i with
    | zero => exact edge
    | succ i => exact C.step i (by omega)
  · intro i hi
    cases i with
    | zero => exact hz
    | succ i => exact C.mem i (by omega)

/-- In the absence of a masked path, a mark strictly short of the far end forces the first
vertex to be marked: otherwise extend the prefix back one edge to its marked anchor. -/
theorem force_start (C : Chain T B m f) (none : ¬PathIn T B M k) (hm : m ≤ k)
    {z : X} (hz : z ∈ B.verts) (pin : z ∈ M) (edge : T.Adj z (f 0))
    (fresh : ∀ i, i ≤ m → f i ≠ z) {t : ℕ} (ht : t < m) (mark : f t ∈ M) : f 0 ∈ M := by
  by_contra free
  have C' := C.prepend ht.le hz edge (fun i hi ↦ fresh i (hi.trans ht.le))
  exact none (C'.path_of_hole (by omega) pin mark (i := 1) (by omega) free)

/-- The reflected version of `force_start`. -/
theorem force_end (C : Chain T B m f) (none : ¬PathIn T B M k) (hm : m ≤ k)
    {z : X} (hz : z ∈ B.verts) (pin : z ∈ M) (edge : T.Adj z (f m))
    (fresh : ∀ i, i ≤ m → f i ≠ z) {t : ℕ} (ht : 0 < t) (htm : t ≤ m) (mark : f t ∈ M) :
    f m ∈ M := by
  have e : m-(m-t) = t := by omega
  simpa only [Nat.sub_zero] using C.reverse.force_start none hm hz pin (by simpa using edge)
    (fun i _ ↦ fresh (m-i) (Nat.sub_le m i)) (t := m-t) (by omega)
    (show f (m-(m-t)) ∈ M by rwa [e])

end Chain
end Erdos571.Cat.Mask
