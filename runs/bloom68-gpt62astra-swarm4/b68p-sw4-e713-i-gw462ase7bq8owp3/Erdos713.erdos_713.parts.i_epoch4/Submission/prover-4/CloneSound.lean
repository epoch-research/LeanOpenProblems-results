import Submission.Encoding

/-! # Soundness of the eight-clone encoding

A copy of `J` in an eight-clone of a square-free base projects to a copy of `B`.
The projection need not be injective on `J`: it is the books and port links that
force the fifteen distinct roles needed for `B`.
-/

open SimpleGraph Finset

namespace E713

variable {V : Type*} {F : SimpleGraph V}

/-- A set of labels of a copy projecting to a single vertex has at most eight members. -/
private theorem fibre_bound (f : J.Copy (eightClone F)) {s : Finset JV} {v : V}
    (hs : ∀ x ∈ s, (f x).1 = v) : s.card ≤ 8 := by
  let slot (x : s) := (f x.val).2
  have hinj : Function.Injective slot := by
    intro x y h
    exact Subtype.ext (f.injective (Prod.ext ((hs x x.prop).trans (hs y y.prop).symm) h))
  simpa using Fintype.card_le_of_injective slot hinj

private theorem mem_full_fibre (f : J.Copy (eightClone F)) {s : Finset JV} {v : V}
    (hs : ∀ x ∈ s, (f x).1 = v) (hc : 8 ≤ s.card) {y : JV} (hy : (f y).1 = v) : y ∈ s := by
  classical
  by_contra hn
  have bound : (insert y s).card ≤ 8 := by
    apply fibre_bound f (v := v)
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hy
    · exact hs x hx
  rw [card_insert_of_notMem hn] at bound
  omega

private theorem project_inc (f : J.Copy (eightClone F)) {p : JP} {l : JL} (h : incJ p l) :
    F.Adj (f (.inl p)).1 (f (.inr l)).1 :=
  f.toHom.map_adj (show J.Adj (.inl p) (.inr l) from h)

/-- A square in the copy co-projects on at least one of its two diagonals. -/
private theorem project_square (f : J.Copy (eightClone F)) (hsq : SqFree F)
    {p q : JP} {l m : JL} (hpl : incJ p l) (hql : incJ q l) (hqm : incJ q m) (hpm : incJ p m) :
    (f (.inl p)).1 = (f (.inl q)).1 ∨ (f (.inr l)).1 = (f (.inr m)).1 :=
  hsq (project_inc f hpl) (project_inc f hql).symm (project_inc f hqm) (project_inc f hpm).symm

private theorem book_page (f : J.Copy (eightClone F)) (hsq : SqFree F) (r : Rt) (i : Fin 14) :
    (f (.inl (.bookA r i))).1 = (f (.inl (.hub r))).1 ∨
      (f (.inr (.bookB r i))).1 = (f (.inr (rootLine r))).1 := by
  apply project_square f hsq
  · exact ⟨rfl, rfl⟩
  · exact rfl
  · cases r <;> rfl
  · cases r <;> rfl

/-- Only the root and its own `bookB` labels can use slots over the root of a book. -/
theorem book_root_saturated (f : J.Copy (eightClone F)) (hsq : SqFree F) (r : Rt) (y : JV)
    (hy : (f y).1 = (f (.inr (rootLine r))).1) :
    y = .inr (rootLine r) ∨ ∃ i, y = .inr (.bookB r i) := by
  classical
  let b : Fin 14 ↪ JV := ⟨fun i ↦ .inr (.bookB r i), by intro i j h; simpa using h⟩
  let a : Fin 14 ↪ JV := ⟨fun i ↦ .inl (.bookA r i), by intro i j h; simpa using h⟩
  -- Pages in S spend a slot at the root. All remaining pages must spend a slot at the hub.
  let S := univ.filter (fun i : Fin 14 ↦ (f (b i)).1 = (f (.inr (rootLine r))).1)
  have inS {i : Fin 14} : i ∈ S ↔ (f (b i)).1 = (f (.inr (rootLine r))).1 := by simp [S]
  let roots := insert (.inr (rootLine r)) (S.map b)
  let hubs := insert (.inl (.hub r)) (Sᶜ.map a)
  have hroots : ∀ x ∈ roots, (f x).1 = (f (.inr (rootLine r))).1 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · rfl
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact inS.mp hi
  have hhubs : ∀ x ∈ hubs, (f x).1 = (f (.inl (.hub r))).1 := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · rfl
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact (book_page f hsq r i).resolve_right (fun h ↦ (mem_compl.mp hi) (inS.mpr h))
  have freshRoot : Sum.inr (rootLine r) ∉ S.map b := by
    intro h
    obtain ⟨i, _, he⟩ := mem_map.mp h
    cases r <;> cases he
  have freshHub : Sum.inl (.hub r) ∉ Sᶜ.map a := by
    intro h
    obtain ⟨i, _, he⟩ := mem_map.mp h
    cases he
  have cr : roots.card = S.card + 1 := by simp [roots, card_insert_of_notMem freshRoot]
  have ch : hubs.card = Sᶜ.card + 1 := by simp [hubs, card_insert_of_notMem freshHub]
  have total : S.card + Sᶜ.card = 14 := by simp
  have cap := fibre_bound f hhubs
  have full : y ∈ roots := mem_full_fibre f hroots (by omega) hy
  rcases mem_insert.mp full with he | h
  · exact .inl he
  · obtain ⟨i, _, he⟩ := mem_map.mp h
    exact .inr ⟨i, he.symm⟩

/-- The second witness is not reserved by the first witness's book, so a link's
port diagonal, rather than its witness diagonal, must co-project. -/
private theorem link_base (f : J.Copy (eightClone F)) (hsq : SqFree F) (p : Fin 7) (i : Fin 7) :
    (f (.inl (.port p i.succ))).1 = (f (.inl (.port p i.castSucc))).1 := by
  let e : Link := (p, i)
  have left : atLink e p i.castSucc := ⟨rfl, .inl rfl⟩
  have right : atLink e p i.succ := ⟨rfl, .inr rfl⟩
  have square := project_square f hsq (p := .port p i.succ) (q := .port p i.castSucc)
    (l := .second e) (m := .first e) right left left right
  apply square.resolve_right
  intro he
  rcases book_root_saturated f hsq (.inr e) (.inr (.second e)) he with h | ⟨j, h⟩ <;> cases h

private theorem port_base (f : J.Copy (eightClone F)) (hsq : SqFree F) (p : Fin 7) (a : Fin 8) :
    (f (.inl (.port p a))).1 = (f (.inl (.port p 0))).1 := by
  induction a using Fin.induction with
  | zero => rfl
  | succ i ih => exact (link_base f hsq p i).trans ih

private theorem ports_saturated (f : J.Copy (eightClone F)) (hsq : SqFree F) (p : Fin 7) (y : JV)
    (hy : (f y).1 = (f (.inl (.port p 0))).1) : ∃ a, y = .inl (.port p a) := by
  let ports : Fin 8 ↪ JV := ⟨fun a ↦ .inl (.port p a), by intro i j h; simpa using h⟩
  have hs : ∀ x ∈ univ.map ports, (f x).1 = (f (.inl (.port p 0))).1 := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_map.mp hx
    exact port_base f hsq p a
  obtain ⟨a, _, ha⟩ := mem_map.mp (mem_full_fibre f hs (by simp) hy)
  exact ⟨a, ha.symm⟩

/-- Use port zero to represent each point; keep each old line as its own representative. -/
private def representative : BV → JV
  | .inl p => .inl (.port p 0)
  | .inr l => .inr (.old l)

private theorem roles_injective (f : J.Copy (eightClone F)) (hsq : SqFree F) :
    Function.Injective (fun x ↦ (f (representative x)).1) := by
  rintro (p|l) (q|m) he
  · obtain ⟨a, ha⟩ := ports_saturated f hsq q (.inl (.port p 0)) he
    cases ha
    rfl
  · rcases book_root_saturated f hsq (.inl m) (.inl (.port p 0)) he with h | ⟨i, h⟩ <;> cases h
  · obtain ⟨a, ha⟩ := ports_saturated f hsq q (.inr (.old l)) he
    cases ha
  · rcases book_root_saturated f hsq (.inl m) (.inr (.old l)) he with h | ⟨i, h⟩
    · cases h
      rfl
    · cases h

private theorem project_old_inc (f : J.Copy (eightClone F)) (hsq : SqFree F)
    {p : Fin 7} {l : Fin 8} (h : incB p l) :
    F.Adj (f (.inl (.port p 0))).1 (f (.inr (.old l))).1 := by
  rw [← port_base f hsq p (portAt p l)]
  exact project_inc f (p := .port p (portAt p l)) (l := .old l) ⟨h, rfl⟩

/-- Read the point and old line roles of a `J` copy as a `B` copy in the base. -/
def copyOfEightClone (f : J.Copy (eightClone F)) (hsq : SqFree F) : B.Copy F where
  toHom := ⟨fun x ↦ (f (representative x)).1, by
    rintro (p|l) (q|m) h
    · exact False.elim h
    · exact project_old_inc f hsq h
    · exact (project_old_inc f hsq h).symm
    · exact False.elim h⟩
  injective' := roles_injective f hsq

/-- An eight-clone of a square-free, `B`-free graph is `J`-free. -/
theorem clone_sound {V : Type*} (F : SimpleGraph V) (hsq : SqFree F) (hB : B.Free F) :
    J.Free (eightClone F) := by
  rintro ⟨f⟩
  exact hB ⟨copyOfEightClone f hsq⟩

end E713
