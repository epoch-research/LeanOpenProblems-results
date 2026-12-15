import FormalConjecturesUtil

/-!
# A parity obstruction with six colors: the link calculation

Work over `F = ℤ/2`. Fix a color `i`. A cycle on the remaining five colors
is stored as a symmetric matrix with vanishing diagonal and zero row sums.
For a region of color `i`, the link `L` counts junctions involving the
region, and `S` is the sum of links of the nearby regions of color `i`.
`G` records which edges occur nearby, *without* cancellation.

The disk condition used here is a collection of small linear systems.
At a junction with colors `i,j,k`, let `T a b` count triangles with the
three colors complementary to `i,a,b` in the disk, with a correction of
one for `{a,b} = {j,k}`. If no two complementary junctions occur together
in this disk, and the boundary is the complementary color triangle, then
`T` gives the certificate in `Disk`.
-/

namespace Erdos508.Parity

abbrev Color := Fin 6
abbrev F := ZMod 2
abbrev Table := Color → Color → F

variable {i j k l m n : Color}

def Three (i j k : Color) : Prop := i ≠ j ∧ i ≠ k ∧ j ≠ k

def Six (i j k l m n : Color) : Prop :=
  i ≠ j ∧ i ≠ k ∧ i ≠ l ∧ i ≠ m ∧ i ≠ n ∧
  j ≠ k ∧ j ≠ l ∧ j ≠ m ∧ j ≠ n ∧ k ≠ l ∧ k ≠ m ∧ k ≠ n ∧
  l ≠ m ∧ l ≠ n ∧ m ≠ n

lemma Three.extend (h : Three i j k) : ∃ l m n, Six i j k l m n := by
  obtain ⟨hij,hik,hjk⟩ := h
  obtain ⟨l, -, hl⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {i,j,k}) (t := Finset.univ) (by simp [*, Finset.card_insert_of_notMem])
  simp at hl
  obtain ⟨m, -, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {l,i,j,k}) (t := Finset.univ) (by simp [*, Finset.card_insert_of_notMem])
  simp at hm
  obtain ⟨n, -, hn⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := {m,l,i,j,k}) (t := Finset.univ) (by simp [*, Finset.card_insert_of_notMem])
  simp at hn
  exact ⟨l,m,n,by grind [Six]⟩

lemma Six.enum (h : Six i j k l m n) :
    Function.Bijective (![i,j,k,l,m,n] : Color → Color) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_,rfl⟩
  intro a b
  fin_cases a <;> fin_cases b <;> simp <;> grind only [Six]

lemma Six.cases (h : Six i j k l m n) (x : Color) :
    x = i ∨ x = j ∨ x = k ∨ x = l ∨ x = m ∨ x = n := by
  obtain ⟨a, ha⟩ := h.enum.surjective x
  fin_cases a <;> simp at ha <;> simp [← ha]

lemma Six.sum {M : Type*} [AddCommMonoid M] (h : Six i j k l m n) (f : Color → M) :
    ∑ x, f x = f i + (f j + (f k + (f l + (f m + f n)))) := by
  rw [← (Equiv.ofBijective _ h.enum).sum_comp f]
  simp [Fin.sum_univ_succ]

lemma F.add_eq_zero (x : F) : x + x = 0 := by
  rw [← two_mul, show (2 : F) = 0 by decide, zero_mul]

lemma F.eq_of_add_zero : ∀ x y : F, x + y = 0 → x = y := by decide
lemma F.ne_zero : ∀ x : F, x ≠ 0 → x = 1 := by decide

structure Cycle (i : Color) (L : Table) : Prop where
  symm : ∀ x y, L x y = L y x
  diag : ∀ x, L x x = 0
  base : ∀ x, L i x = 0
  even : ∀ x, ∑ y, L x y = 0

variable {L : Table}

lemma Cycle.good (z : Cycle i L) (h : L j k ≠ 0) : Three i j k := by
  unfold Three
  have := z.base k
  have := z.base j
  have := z.symm j k
  have := z.diag k
  grind

lemma Cycle.row (z : Cycle i L) (s : Six i j k l m n) :
    L j k + (L j l + (L j m + L j n)) = 0 := by
  have h := z.even j
  rwa [s.sum, z.symm j i, z.base, z.diag, zero_add, zero_add] at h

lemma Cycle.more (z : Cycle i L) (s : Six i j k l m n) (e : L j k ≠ 0) :
    L j l ≠ 0 ∨ L j m ≠ 0 ∨ L j n ≠ 0 := by
  by_contra! h
  apply e
  simpa [h.1,h.2.1,h.2.2] using z.row s

lemma Cycle.next (z : Cycle i L) (e : L j k ≠ 0) :
    ∃ l m n, Six i j k l m n ∧ L j l ≠ 0 := by
  obtain ⟨l,m,n,s⟩ := (z.good e).extend
  rcases z.more s e with h | h | h
  · exact ⟨l,m,n,s,h⟩
  · exact ⟨m,n,l,by grind only [Six],h⟩
  · exact ⟨n,l,m,by grind only [Six],h⟩

/-- In the disk test at the edge `jk`, `T` agrees with the indicator of `jk`
on the whole graph `G`. Its coboundary is specified on all ten triples. -/
structure Disk (i j k : Color) (G : Color → Color → Prop) (S T : Table) : Prop where
  symm : ∀ a b, T a b = T b a
  onGraph : ∀ a b, G a b → T a b = if (a = j ∧ b = k) ∨ (a = k ∧ b = j) then 1 else 0
  cob : ∀ {x y a b c}, Six i x y a b c → S x y = T a b + T a c + T b c

structure Link (i : Color) where
  G : Color → Color → Prop
  L : Table
  S : Table
  localCycle : Cycle i L
  nearCycle : Cycle i S
  localEdge : ∀ {a b}, L a b ≠ 0 → G a b
  nearEdge : ∀ {a b}, S a b ≠ 0 → G a b
  witness : ∀ {a b}, L a b ≠ 0 → ∃ T, Disk i a b G S T

namespace Link

variable (A : Link i)

/- The complementary-pair matrix is alternating. This is its quadratic form. -/
private lemma alternating (a b c d e f g h r s : F) :
    a * (h + r + s) + b * (f + g + s) + c * (e + g + r) + d * (e + f + h) +
    e * (c + d + s) + f * (b + d + r) + g * (b + c + h) + h * (a + d + g) +
    r * (a + c + f) + s * (a + b + e) = 0 := by
  rw [show (0 : F) = 2 * (a * (h + r + s) + b * (f + g + s) + c * (e + g + r) +
      d * (e + f + h) + e * s + f * r + g * h) by rw [show (2 : F) = 0 by decide, zero_mul]]
  ring

/-- An edge of odd local multiplicity has even near multiplicity. -/
lemma even_at (h : A.L j k ≠ 0) : A.S j k = 0 := by
  obtain ⟨l,m,n,s⟩ := (A.localCycle.good h).extend
  obtain ⟨T, d⟩ := A.witness h
  have aux (a b : Color) (he : ¬ ((a = j ∧ b = k) ∨ (a = k ∧ b = j))) :
      T a b * A.S a b = 0 := by
    by_cases h' : A.S a b = 0
    · rw [h', mul_zero]
    rw [d.onGraph _ _ (A.nearEdge h'), if_neg he, zero_mul]
  have z := alternating (T j k) (T j l) (T j m) (T j n) (T k l) (T k m) (T k n)
    (T l m) (T l n) (T m n)
  rw [← d.cob (x := j) (y := k) s,
      ← d.cob (x := j) (y := l) (a := k) (b := m) (c := n) (by grind only [Six]),
      ← d.cob (x := j) (y := m) (a := k) (b := l) (c := n) (by grind only [Six]),
      ← d.cob (x := j) (y := n) (a := k) (b := l) (c := m) (by grind only [Six]),
      ← d.cob (x := k) (y := l) (a := j) (b := m) (c := n) (by grind only [Six]),
      ← d.cob (x := k) (y := m) (a := j) (b := l) (c := n) (by grind only [Six]),
      ← d.cob (x := k) (y := n) (a := j) (b := l) (c := m) (by grind only [Six]),
      ← d.cob (x := l) (y := m) (a := j) (b := k) (c := n) (by grind only [Six]),
      ← d.cob (x := l) (y := n) (a := j) (b := k) (c := m) (by grind only [Six]),
      ← d.cob (x := m) (y := n) (a := j) (b := k) (c := l) (by grind only [Six])] at z
  rw [aux j l (by grind only [Six]), aux j m (by grind only [Six]), aux j n (by grind only [Six]),
      aux k l (by grind only [Six]), aux k m (by grind only [Six]), aux k n (by grind only [Six]),
      aux l m (by grind only [Six]), aux l n (by grind only [Six]), aux m n (by grind only [Six]),
      d.onGraph _ _ (A.localEdge h), if_pos (Or.inl ⟨rfl,rfl⟩), one_mul] at z
  simpa using z

/-- A triangle of `G` containing a local edge forces the opposite edge in `S`. -/
lemma opposite (s : Six i j k l m n) (e : A.L j k ≠ 0) (f : A.G j l) (g : A.G k l) :
    A.S m n = 1 := by
  obtain ⟨T,d⟩ := A.witness e
  rw [d.cob (a := j) (b := k) (c := l) (by grind only [Six]),
    d.onGraph _ _ (A.localEdge e), d.onGraph _ _ f, d.onGraph _ _ g,
    if_pos (Or.inl ⟨rfl,rfl⟩), if_neg (by grind only [Six]), if_neg (by grind only [Six])]
  simp

/-- No local edge can then have an endpoint outside the triangle. -/
lemma outside (s : Six i j k l m n) (e : A.L j k ≠ 0) (f : A.G j l) (g : A.G k l)
    (b : Color) : A.L m b = 0 := by
  by_contra h
  obtain ⟨T,d⟩ := A.witness h
  have E := A.opposite s e f g
  rw [d.cob (a := j) (b := k) (c := l) (by grind only [Six]),
    d.onGraph _ _ (A.localEdge e), d.onGraph _ _ f, d.onGraph _ _ g,
    if_neg (by grind only [Six]), if_neg (by grind only [Six]), if_neg (by grind only [Six])] at E
  simp at E

private lemma no_path (s : Six i j k l m n) (e : A.L j k ≠ 0)
    (f : A.L j l ≠ 0) (g : A.L k m ≠ 0) : False := by
  have hkl : A.L k l = 0 := by
    by_contra u
    apply g
    rw [A.localCycle.symm, A.outside s e (A.localEdge f) (A.localEdge u)]
  have hjm : A.L j m = 0 := by
    by_contra u
    apply f
    rw [A.localCycle.symm, A.outside (l := m) (n := n) (by grind only [Six]) e
      (A.localEdge u) (A.localEdge g)]
  obtain ⟨T,d⟩ := A.witness e
  have t₀ := d.onGraph _ _ (A.localEdge e)
  have t₁ := d.onGraph _ _ (A.localEdge f)
  have t₂ := d.onGraph _ _ (A.localEdge g)
  rw [if_pos (Or.inl ⟨rfl,rfl⟩)] at t₀
  rw [if_neg (by grind only [Six])] at t₁ t₂
  have a := d.cob (x := j) (y := k) (a := l) (b := m) (c := n) s
  have b := d.cob (x := j) (y := l) (a := k) (b := m) (c := n) (by grind only [Six])
  have c := d.cob (x := k) (y := m) (a := j) (b := l) (c := n) (by grind only [Six])
  rw [A.even_at e] at a
  rw [A.even_at f,t₂,zero_add] at b
  rw [A.even_at g,t₁,zero_add] at c
  have b' := F.eq_of_add_zero _ _ b.symm
  have c' := F.eq_of_add_zero _ _ c.symm
  by_cases w : A.L l m ≠ 0
  · have tw := d.onGraph _ _ (A.localEdge w)
    rw [if_neg (by grind only [Six])] at tw
    rw [tw, zero_add] at a
    have v := d.cob (x := l) (y := m) (a := j) (b := k) (c := n) (by grind only [Six])
    rw [A.even_at w,t₀,add_assoc,b',c',← a,add_zero] at v
    simp at v
  push Not at w
  have ln : A.L l n ≠ 0 := by
    have v := A.localCycle.more (j := l) (k := j) (l := k) (m := m) (n := n)
      (by grind only [Six]) (by rwa [A.localCycle.symm])
    rwa [A.localCycle.symm l k,hkl,w,or_iff_right (not_not.mpr rfl),
      or_iff_right (not_not.mpr rfl)] at v
  have mn : A.L m n ≠ 0 := by
    have v := A.localCycle.more (j := m) (k := k) (l := j) (m := l) (n := n)
      (by grind only [Six]) (by rwa [A.localCycle.symm])
    simpa [A.localCycle.symm m j,A.localCycle.symm m l,hjm,w] using v
  have u := d.onGraph _ _ (A.localEdge ln)
  rw [if_neg (by grind only [Six])] at u
  have vl := d.cob (x := l) (y := n) (a := j) (b := k) (c := m) (by grind only [Six])
  have vm := d.cob (x := m) (y := n) (a := j) (b := k) (c := l) (by grind only [Six])
  rw [A.even_at ln, t₀, t₂, add_zero] at vl
  rw [A.even_at mn, t₀, t₁, add_zero] at vm
  have v := d.cob (x := j) (y := m) (a := k) (b := l) (c := n) (by grind only [Six])
  rw [← F.eq_of_add_zero _ _ vm.symm, b', u, add_zero] at v
  have w' := d.onGraph _ _ (A.localEdge mn)
  rw [if_neg (by grind only [Six])] at w'
  rw [w', add_zero] at v
  have r := d.onGraph _ _ (A.nearEdge (v ▸ one_ne_zero : A.S j m ≠ 0))
  rw [if_neg (by grind only [Six])] at r
  exact one_ne_zero ((F.eq_of_add_zero _ _ vl.symm).trans r)

/-- Any pair of local edges meeting at `j` completes a triangle. -/
lemma close_triangle (s : Six i j k l m n) (e : A.L j k ≠ 0) (f : A.L j l ≠ 0) :
    A.L k l ≠ 0 := by
  have v := A.localCycle.more (j := k) (k := j) (l := l) (m := m) (n := n)
    (by grind only [Six]) (by rwa [A.localCycle.symm])
  rcases v with h|h|h
  · exact h
  · exact (A.no_path s e f h).elim
  · exact (A.no_path (n := m) (by grind only [Six]) e f h).elim

/-- The only possible label pairs of odd multiplicity are the three sides
of a single triangle, and the complementary pair has odd near multiplicity. -/
theorem triangle (e : A.L j k ≠ 0) :
    ∃ l m n, Six i j k l m n ∧ A.L j l ≠ 0 ∧ A.L k l ≠ 0 ∧ A.S m n = 1 ∧
      (∀ b, A.L m b = 0) ∧ (∀ b, A.L n b = 0) := by
  obtain ⟨l,m,n,s,f⟩ := A.localCycle.next e
  have g := A.close_triangle s e f
  have f' := A.localEdge f
  have g' := A.localEdge g
  exact ⟨l,m,n,s,f,g,A.opposite s e f' g',A.outside s e f' g',
    A.outside (n := m) (by grind only [Six]) e f' g'⟩

private lemma arm (s : Six i j k l m n) (e : A.L j k ≠ 0) (f : A.L j l ≠ 0)
    (r : A.G j m) : A.S j m ≠ 0 := by
  have g := A.close_triangle s e f
  have u := A.opposite s e (A.localEdge f) (A.localEdge g)
  have t := A.nearCycle.more (j := m) (k := n) (l := j) (m := k) (n := l)
    (by grind only [Six]) (by rw [u]; exact one_ne_zero)
  rcases t with h|h|h
  · rwa [A.nearCycle.symm]
  · rw [A.nearCycle.symm] at h
    apply (f _).elim
    rw [A.localCycle.symm]
    exact A.outside (n := n) (by grind only [Six]) e r (A.nearEdge h) _
  · rw [A.nearCycle.symm] at h
    apply (e _).elim
    rw [A.localCycle.symm]
    exact A.outside (n := n) (by grind only [Six]) f r (A.nearEdge h) _

/-- Transfer at a contact. Two regions of the same color with an odd local
contribution at `j` have exactly the same row, provided each sees the other's
edges and the near rows agree. -/
theorem propagate (B : Link i) (e : A.L j k ≠ 0) (f : B.L j l ≠ 0)
    (r : A.G j l) (agree : A.S j l = B.S j l) : A.L j l ≠ 0 := by
  obtain ⟨a,b,c,s,h,_,_,_,_⟩ := A.triangle e
  rcases s.cases l with rfl|rfl|rfl|rfl|rfl|rfl
  · exact (by have := B.localCycle.good f; grind only [Three])
  · exact (f (B.localCycle.diag _)).elim
  · exact e
  · exact h
  · exact (A.arm s e h r (agree.trans (B.even_at f))).elim
  · exact (A.arm (n := b) (by grind only [Six]) e h r (agree.trans (B.even_at f))).elim

end Link
end Erdos508.Parity
