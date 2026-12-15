import Submission.Contact

/-!
# Six-color diagrams and the disk test

A diagram records trichromatic faces (`J`), the region incident to each
of their colors (`C`), and which pairs of faces are near. The near relation
need *not* be transitive. Boundary conditions are local, so we can use a
finite diagram even when modeling part of a coloring of the entire plane.
-/

namespace Erdos508.Parity

open Finset
open scoped Classical

variable {J C : Type*} {i j k l m n : Color}

noncomputable def bit (p : Prop) : F := if p then 1 else 0

@[simp] lemma bit_pos {p : Prop} (h : p) : bit p = 1 := if_pos h
@[simp] lemma bit_neg {p : Prop} (h : ¬p) : bit p = 0 := if_neg h
@[simp] lemma bit_ne_zero {p : Prop} : bit p ≠ 0 ↔ p := by
  by_cases h : p <;> simp [h]

lemma bit_or {p q : Prop} (h : ¬(p ∧ q)) : bit (p ∨ q) = bit p + bit q := by
  by_cases hp : p
  · simp [hp, show ¬q from fun hq => h ⟨hp,hq⟩]
  simp [hp]

noncomputable def parity [Fintype J] (f : J → Prop) : F := ∑ x, bit (f x)

lemma parity_congr [Fintype J] {f g : J → Prop} (h : ∀ x, f x ↔ g x) :
    parity f = parity g := congrArg parity (funext fun x => propext (h x))

lemma parity_nz [Fintype J] {f : J → Prop} (h : parity f ≠ 0) : ∃ x, f x := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x,bit_ne_zero.mp hx⟩

lemma parity_false [Fintype J] {f : J → Prop} (h : ∀ x, ¬f x) : parity f = 0 := by
  by_contra h'
  obtain ⟨x,hx⟩ := parity_nz h'
  exact h x hx

lemma Three.card (h : Three i j k) : (#{i,j,k} : ℕ) = 3 := by
  obtain ⟨_,_,_⟩ := h
  simp [*,card_insert_of_notMem]

lemma three_of_card (h : (#{i,j,k} : ℕ) = 3) : Three i j k := by
  have z (x y : Color) : (#{x,y} : ℕ) ≤ 2 := by
    by_cases g : x = y <;> simp [g]
  unfold Three
  refine ⟨?_,?_,?_⟩ <;> intro e <;> subst_vars <;> simp [pair_comm] at h <;> grind

lemma mem3 (i j k x : Color) : x ∈ ({i,j,k} : Finset Color) ↔ x = i ∨ x = j ∨ x = k := by
  simp

lemma card3_eq {p : Finset Color} (hp : p.card = 3) (h : Three i j k)
    (hi : i ∈ p) (hj : j ∈ p) (hk : k ∈ p) : p = {i,j,k} := by
  symm
  apply Finset.eq_of_subset_of_card_le _ (by rw [hp,h.card])
  intro x hx
  rw [mem3] at hx
  grind

/-- A trichromatic face has three incident regions. `cell t i` is read
only for `i ∈ pal t`. -/
structure Diagram (J C : Type*) where
  pal : J → Finset Color
  card : ∀ t, (pal t).card = 3
  cell : J → Color → C
  near : J → J → Prop
  refl : ∀ t, near t t
  symm : ∀ {u v}, near u v → near v u
  compat : ∀ {t u v i}, i ∈ pal t → i ∈ pal u → i ∈ pal v →
    cell t i = cell u i → (near t v ↔ near u v)

namespace Diagram

variable (D : Diagram J C) {t u v : J}

lemma three (h : D.pal t = {i,j,k}) : Three i j k :=
  three_of_card (h ▸ D.card t)

lemma mems (h : D.pal t = {i,j,k}) : i ∈ D.pal t ∧ j ∈ D.pal t ∧ k ∈ D.pal t := by
  simp [h]

lemma near_of_eq (it : i ∈ D.pal t) (iu : i ∈ D.pal u) (h : D.cell t i = D.cell u i) :
    D.near t u := (D.compat it iu iu h).mpr (D.refl _)

variable [Fintype J]

/-- Matrix of incidences of the triangles in `P` with the given color `i`. -/
noncomputable def mat (P : J → Prop) (i : Color) : Table := fun x y =>
  parity (fun t => P t ∧ D.pal t = {i,x,y})

noncomputable def bd (P : J → Prop) (x y : Color) : F :=
  parity (fun t => P t ∧ x ∈ D.pal t ∧ y ∈ D.pal t)

lemma mat_symm (P : J → Prop) (i x y : Color) : D.mat P i x y = D.mat P i y x := by
  unfold mat
  simp only [Finset.pair_comm x y]

lemma mat_diag (P : J → Prop) (i x : Color) : D.mat P i x x = 0 := by
  apply parity_false
  intro t ht
  exact (D.three ht.2).2.2 rfl

lemma mat_base (P : J → Prop) (i x : Color) : D.mat P i i x = 0 := by
  apply parity_false
  intro t ht
  exact (D.three ht.2).1 rfl

omit [Fintype J] in
lemma single_row (i x : Color) (t : J) (h : i ≠ x) :
    ∑ y : Color, bit (D.pal t = {i,x,y}) = bit (i ∈ D.pal t ∧ x ∈ D.pal t) := by
  have f (y : Color) (hy : D.pal t = {i,x,y}) : i ∈ D.pal t ∧ x ∈ D.pal t :=
    ⟨(D.mems hy).1,(D.mems hy).2.1⟩
  by_cases hx : i ∈ D.pal t ∧ x ∈ D.pal t
  · have hc : #{i,x} < (D.pal t).card := by simp [D.card,h]
    obtain ⟨a,ha,hn⟩ := exists_mem_notMem_of_card_lt_card hc
    simp at hn
    have h₀ := card3_eq (D.card t) (show Three i x a by grind only [Three]) hx.1 hx.2 ha
    rw [Finset.sum_eq_single a,bit_pos h₀,bit_pos hx]
    · intro b _ hb
      apply bit_neg
      intro he
      have := (mem3 i x b a).mp (he ▸ ha)
      grind
    simp
  · rw [bit_neg hx]
    exact sum_eq_zero fun y _ => bit_neg (fun hy => hx (f y hy))

lemma mat_row (P : J → Prop) (i x : Color) (h : i ≠ x) :
    ∑ y, D.mat P i x y = D.bd P i x := by
  unfold mat bd parity
  rw [Finset.sum_comm]
  refine sum_congr rfl fun t _ => ?_
  by_cases hp : P t
  · simpa [hp] using D.single_row i x t h
  simp [hp]

lemma mat_cycle (P : J → Prop) (i : Color) (h : ∀ x, i ≠ x → D.bd P i x = 0) :
    Cycle i (D.mat P i) where
  symm := D.mat_symm P i
  diag := D.mat_diag P i
  base := D.mat_base P i
  even x := by
    by_cases hx : i = x
    · subst x; simp [mat_base]
    · exact (D.mat_row P i x hx).trans (h _ hx)

/-- Count faces with the three complementary colors. -/
noncomputable def opposed (P : J → Prop) (i : Color) : Table := fun a b =>
  parity (fun t => P t ∧ i ∉ D.pal t ∧ a ∉ D.pal t ∧ b ∉ D.pal t)

variable {x y a b c : Color}

lemma opposed_eq (P : J → Prop) (s : Six i x y a b c) :
    D.opposed P i a b = D.mat P x y c := by
  apply parity_congr
  intro v
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨hi,ha,hb⟩
    apply eq_of_subset_of_card_le
    · intro z hz
      have := s.cases z
      rw [mem3]
      grind
    · rw [D.card, Three.card (show Three x y c by grind only [Three,Six])]
  · intro h
    rw [h,mem3,mem3,mem3]
    grind only [Six]

lemma split_bd (P : J → Prop) (s : Six i x y a b c) :
    D.bd P x y = D.mat P i x y + D.opposed P i a b + D.opposed P i a c +
      D.opposed P i b c := by
  have h : D.mat P x y i = D.mat P i x y := by
    apply parity_congr
    intro v
    rw [show ({x,y,i} : Finset Color) = {i,x,y} by ext; simp; tauto]
  have p := D.mat_row P x y (by grind only [Six])
  rw [s.sum, D.mat_symm P x y x, D.mat_base, D.mat_diag, zero_add, zero_add,h] at p
  rw [← p, D.opposed_eq P s, D.opposed_eq (x := x) (y := y) (c := b) P (by grind only [Six]),
    D.opposed_eq (x := x) (y := y) (c := a) P (by grind only [Six])]
  ac_rfl

def hit (j k a b : Color) : Prop := (a = j ∧ b = k) ∨ (a = k ∧ b = j)

omit [Fintype J] in
lemma complement_bd (s : Six i x y a b c) (p : D.pal t = {i,j,k}) :
    bit (x ∉ D.pal t ∧ y ∉ D.pal t) =
      bit (hit j k a b) + bit (hit j k a c) + bit (hit j k b c) := by
  have dj := s.cases j
  have dk := s.cases k
  have h := D.three p
  rw [← bit_or (by grind only [hit,Three,Six]), ← bit_or (by grind only [hit,Three,Six])]
  apply congrArg bit
  rw [p,mem3,mem3]
  apply propext
  grind only [hit,Three,Six]

/-- All tests here involve only the center and its immediate neighbors. -/
structure Well (t : J) : Prop where
  link : ∀ {i}, i ∈ D.pal t → ∀ x, i ≠ x → D.bd (fun u => D.cell u i = D.cell t i) i x = 0
  disk : ∀ x y, x ≠ y → D.bd (D.near t) x y = bit (x ∉ D.pal t ∧ y ∉ D.pal t)
  noclash : ∀ {u v}, D.near t u → D.near t v → ¬Disjoint (D.pal u) (D.pal v)

noncomputable def localMat (t : J) (i : Color) : Table :=
  D.mat (fun u => D.cell u i = D.cell t i) i

def observed (t : J) (i : Color) (a b : Color) : Prop :=
  ∃ v, D.near t v ∧ D.pal v = {i,a,b}

lemma nonzero_local (h : D.localMat t i j k ≠ 0) :
    ∃ v, D.cell v i = D.cell t i ∧ D.pal v = {i,j,k} := parity_nz h

lemma local_obs (it : i ∈ D.pal t) (h : D.localMat t i j k ≠ 0) : D.observed t i j k := by
  obtain ⟨v,hc,hp⟩ := D.nonzero_local h
  exact ⟨v,D.near_of_eq it (D.mems hp).1 hc.symm,hp⟩

lemma near_mat (it : i ∈ D.pal t) (iu : i ∈ D.pal u) (eq : D.cell t i = D.cell u i) :
    D.mat (D.near t) i = D.mat (D.near u) i := by
  funext a b
  apply parity_congr
  intro v
  apply and_congr_left
  intro hv
  exact D.compat it iu (D.mems hv).1 eq

lemma disk_of (it : i ∈ D.pal t) (v : J) (hc : D.cell v i = D.cell t i)
    (hp : D.pal v = {i,j,k}) (w : D.Well v) :
    ∃ T, Disk i j k (D.observed t i) (D.mat (D.near t) i) T := by
  have iv := (D.mems hp).1
  rw [D.near_mat it iv hc.symm]
  let B (a b : Color) := bit (hit j k a b)
  refine ⟨fun a b => D.opposed (D.near v) i a b + B a b, ?_,?_,?_⟩
  · intro a b
    congr 1
    · apply parity_congr
      intro z
      tauto
    · exact congrArg bit (propext (by grind only [hit]))
  · rintro a b ⟨u, hu, hpu⟩
    have h₀ : D.opposed (D.near v) i a b = 0 := by
      apply parity_false
      rintro z ⟨hz,hi,ha,hb⟩
      apply w.noclash ((D.compat it iv (D.mems hpu).1 hc.symm).mp hu) hz
      rw [hpu, Finset.disjoint_left]
      intro d hd hd'
      rw [mem3] at hd
      grind
    rw [h₀, zero_add]
    unfold B bit hit
    split_ifs <;> rfl
  · intro x y a b c s
    have E := w.disk x y (by grind only [Six])
    rw [D.split_bd _ s, D.complement_bd s hp] at E
    have r := congrArg (fun z => z + (D.opposed (D.near v) i a b +
      D.opposed (D.near v) i a c + D.opposed (D.near v) i b c)) E
    rw [show D.mat (D.near v) i x y + D.opposed (D.near v) i a b +
        D.opposed (D.near v) i a c + D.opposed (D.near v) i b c =
        D.mat (D.near v) i x y + (D.opposed (D.near v) i a b + D.opposed (D.near v) i a c +
        D.opposed (D.near v) i b c) by ac_rfl, add_assoc, F.add_eq_zero, add_zero] at r
    rw [r]
    unfold B
    ac_rfl

/-- Construction of the algebraic link using the two disk facts. -/
noncomputable def toLink (t : J) (i : Color) (it : i ∈ D.pal t)
    (ok : ∀ u, D.near t u → D.Well u) : Link i where
  G := D.observed t i
  L := D.localMat t i
  S := D.mat (D.near t) i
  localCycle := D.mat_cycle _ i ((ok t (D.refl t)).link it)
  nearCycle := D.mat_cycle _ i fun x hx => by
    rw [(ok t (D.refl t)).disk i x hx]
    simp [it]
  localEdge := D.local_obs it
  nearEdge h := parity_nz h
  witness h := by
    obtain ⟨v,hc,hp⟩ := D.nonzero_local h
    exact D.disk_of it v hc hp (ok v (D.near_of_eq it (D.mems hp).1 hc.symm))

end Diagram
end Erdos508.Parity
