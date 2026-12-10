import Submission.E97ConfigDef

/-!
# A three-level checksum configuration

An index consists of a color, a residue, and one of four copies of that residue.
Ordinary indices carry a single signed bit. Vacancies carry either both bits or
neither. States are *the masks themselves*, not the auxiliary data describing
vacancies and signs. In particular, dummy signs at vacancies are not counted.
-/

namespace E97

abbrev Idx := Fin 5 × (Fin 5 × Fin 4)

namespace Vacancy

abbrev Color := Fin 5
abbrev Slot := Fin 5 × Fin 4
abbrev Row := Color → Slot
abbrev Sign := Idx → Bool
abbrev Bit := Idx × Bool

/-- The bit mask with vacancy set `v`, full pairs `p ⊆ v`, and ordinary signs `s`. -/
def encode (v p : Finset Idx) (s : Sign) : Finset Bit :=
  (p ×ˢ Finset.univ) ∪ ((Finset.univ \ v).image (fun j => (j, s j)))

theorem mem_signed_image (v : Finset Idx) (s : Sign) (j : Idx) (b : Bool) :
    (j,b) ∈ v.image (fun x => (x, s x)) ↔ j ∈ v ∧ s j = b := by
  constructor
  · intro h
    obtain ⟨x, hx, he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact ⟨hx, rfl⟩
  · rintro ⟨hj, rfl⟩
    exact Finset.mem_image.mpr ⟨j, hj, rfl⟩

@[simp] theorem mem_encode {v p : Finset Idx} {s : Sign} {j : Idx} {b : Bool} :
    (j, b) ∈ encode v p s ↔ j ∈ p ∨ (j ∉ v ∧ s j = b) := by
  rw [encode, Finset.mem_union, mem_signed_image _ s]
  simp

theorem card_encode {v p : Finset Idx} (h : p ⊆ v) (s : Sign) :
    (encode v p s).card = p.card * 2 + (100 - v.card) := by
  have hd : Disjoint (p ×ˢ (Finset.univ : Finset Bool))
      ((Finset.univ \ v).image (fun j => (j, s j))) := by
    refine Finset.disjoint_left.mpr ?_
    rintro ⟨j,b⟩ h₁ h₂
    have hj : j ∈ p := (Finset.mem_product.mp h₁).1
    exact (Finset.mem_sdiff.mp ((mem_signed_image _ s j b).mp h₂).1).2 (h hj)
  unfold encode
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _
    (show Function.Injective (fun j : Idx => (j, s j)) from fun _ _ he => congrArg Prod.fst he),
    Finset.card_product, Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp [Idx]

theorem full_encode {v p : Finset Idx} (_h : p ⊆ v) (s : Sign) :
    full (encode v p s) = p := by
  ext j
  by_cases hj : j ∈ p
  · simp [full, hj]
  · cases hs : s j <;> simp [full, hj, hs]

theorem sgn_zero_iff {v p : Finset Idx} (h : p ⊆ v) (s : Sign) (j : Idx) :
    sgn (encode v p s) j = 0 ↔ j ∈ v := by
  by_cases hp : j ∈ p
  · simp [sgn, hp, h hp]
  · by_cases hv : j ∈ v <;> cases hs : s j <;> simp [sgn, hp, hv, hs]

/-- One distinguished vacancy position in a row. -/
def pos (r : Row) (t : Color) : Idx := (t, r t)

@[simp] theorem pos_inj (r : Row) {a b : Color} : pos r a = pos r b ↔ a = b := by
  exact ⟨congrArg Prod.fst, congrArg (pos r)⟩

def holes (r : Row) : Finset Idx := Finset.univ.image (pos r)

@[simp] theorem mem_holes (r : Row) (t : Color) (z : Slot) :
    (t, z) ∈ holes r ↔ r t = z := by simp [holes, pos]

@[simp] theorem pos_mem_holes (r : Row) (t : Color) : pos r t ∈ holes r :=
  (mem_holes r t _).mpr rfl

@[simp] theorem card_holes (r : Row) : (holes r).card = 5 := by
  rw [holes, Finset.card_image_of_injective _ (fun _ _ h => (pos_inj r).1 h)]
  simp [Color]

theorem holes_injective : Function.Injective holes := by
  intro r u h
  funext t
  exact ((mem_holes u t (r t)).mp (h ▸ pos_mem_holes r t)).symm

def checksum (r : Row) : Color := ∑ t, (r t).1

/-- Shapes are witnesses of legality, not part of the identity of a state. -/
inductive Shape where
  | a (r : Row)
  | b (r : Row) (f e : Color) (hne : e ≠ f)
  | c (r : Row) (g : Color) (hne : g ≠ checksum r)

/-- `b` has no vacancy at all in its broken color `f`. -/
def Shape.vac : Shape → Finset Idx
  | .b r f _ _ => (holes r).erase (pos r f)
  | .a r | .c r .. => holes r

def Shape.lev : Shape → Fin 3
  | .a _ => 0
  | .b .. => 1
  | .c .. => 2

def Shape.var : Shape → Idx
  | .a r => pos r (checksum r)
  | .b r _ e _ => pos r e
  | .c r g _ => pos r g

def Shape.fixed : Shape → Finset Idx
  | .c r .. => {pos r (checksum r)}
  | _ => ∅

def Shape.pairs (q : Shape) : Finset Idx := insert q.var q.fixed

def Shape.mask (q : Shape) (s : Sign) : Finset Bit := encode q.vac q.pairs s

theorem Shape.var_not_mem (q : Shape) : q.var ∉ q.fixed := by
  cases q <;> simp_all [Shape.var, Shape.fixed]

theorem Shape.pairs_subset (q : Shape) : q.pairs ⊆ q.vac := by
  cases q <;> simp_all [Shape.pairs, Shape.var, Shape.fixed, Shape.vac, Finset.insert_subset_iff]

theorem Shape.full_mask (q : Shape) (s : Sign) : full (q.mask s) = insert q.var q.fixed :=
  full_encode q.pairs_subset s

theorem Shape.card_mask (q : Shape) (s : Sign) : (q.mask s).card = 97 + q.lev.val := by
  rw [Shape.mask, card_encode q.pairs_subset]
  cases q <;> simp_all [Shape.pairs, Shape.var, Shape.fixed, Shape.vac, Shape.lev,
    Finset.card_erase_of_mem]

theorem Shape.fixed_eq {q q' : Shape} {s s' : Sign} (hl : q.lev = q'.lev)
    (hs : sgn (q.mask s) = sgn (q'.mask s')) : q.fixed = q'.fixed := by
  have hv : q.vac = q'.vac := by
    ext j
    rw [← sgn_zero_iff q.pairs_subset s, ← sgn_zero_iff q'.pairs_subset s']
    exact iff_of_eq (congrArg (fun f : Idx → ℤ => f j = 0) hs)
  cases q <;> cases q' <;> simp_all [Shape.lev, Shape.fixed, Shape.vac, holes_injective.eq_iff]

end Vacancy

/-- The finite type of all legal masks. Witnesses of their description are erased. -/
def State := {m : Finset Vacancy.Bit // ∃ q : Vacancy.Shape, ∃ s : Vacancy.Sign, m = q.mask s}

namespace State

instance : DecidableEq State := inferInstanceAs (DecidableEq (Subtype _))
noncomputable instance : Fintype State := by
  classical
  unfold State
  infer_instance

def ofShape (q : Vacancy.Shape) (s : Vacancy.Sign) : State := ⟨q.mask s, q, s, rfl⟩

instance : Nonempty State := ⟨ofShape (.a (fun _ => (0, 0))) (fun _ => false)⟩

noncomputable def shape (i : State) : Vacancy.Shape := i.property.choose
noncomputable def signs (i : State) : Vacancy.Sign := i.property.choose_spec.choose

theorem eq_mask (i : State) : i.val = i.shape.mask i.signs := i.property.choose_spec.choose_spec

end State

namespace Vacancy

/- Three elementary bit operations on the mask. -/

theorem encode_add (v p : Finset Idx) (s : Sign) (a : Idx) :
    encode v (insert a p) s = insert (a,true) (insert (a,false) (encode v p s)) := by
  ext ⟨j,b⟩
  by_cases hj : j = a
  · subst j; cases b <;> simp
  · simp [hj]

theorem encode_break (v p : Finset Idx) (s : Sign) (a : Idx) (b : Bool) (hp : a ∉ p) :
    (encode v (insert a p) s).erase (a,b) = encode (v.erase a) p (Function.update s a (!b)) := by
  ext ⟨j,t⟩
  by_cases hj : j = a
  · subst j; cases t <;> cases b <;> simp [hp]
  · simp [hj]

theorem encode_drop (v p : Finset Idx) (s : Sign) (a : Idx) (hp : a ∉ p) :
    (encode v p s).erase (a,s a) = encode (insert a v) p s := by
  ext ⟨j,b⟩
  by_cases hj : j = a
  · subst j; cases b <;> cases hs : s a <;> simp [hp, hs]
  · simp [hj]

@[simp] theorem mask_a (r : Row) (s : Sign) :
    (Shape.a r).mask s = encode (holes r) {pos r (checksum r)} s := by
  simp [Shape.mask, Shape.pairs, Shape.var, Shape.fixed, Shape.vac]

@[simp] theorem mask_b (r : Row) (f e : Color) (hne : e ≠ f) (s : Sign) :
    (Shape.b r f e hne).mask s = encode ((holes r).erase (pos r f)) {pos r e} s := by
  simp [Shape.mask, Shape.pairs, Shape.var, Shape.fixed, Shape.vac]

@[simp] theorem mask_c (r : Row) (g : Color) (hne : g ≠ checksum r) (s : Sign) :
    (Shape.c r g hne).mask s = encode (holes r) {pos r g, pos r (checksum r)} s := by
  simp [Shape.mask, Shape.pairs, Shape.var, Shape.fixed, Shape.vac]

/-- The remaining vacancies in a broken row. -/
@[simp] theorem mem_erase_hole (r : Row) (f t : Color) (z : Slot) :
    (t,z) ∈ (holes r).erase (pos r f) ↔ t ≠ f ∧ r t = z := by
  by_cases ht : t = f
  · subst t; simp [pos, eq_comm]
  · simp [pos, ht]

theorem holes_update (r : Row) (f : Color) (z : Slot) :
    holes (Function.update r f z) = insert (f,z) ((holes r).erase (pos r f)) := by
  ext ⟨t,u⟩
  rw [mem_holes, Finset.mem_insert, mem_erase_hole]
  by_cases ht : t = f
  · subst t; simp [eq_comm]
  · simp [ht]

/-- The checksum contribution from the four colors other than `f`. -/
def rest (r : Row) (f : Color) : Color := ∑ t ∈ Finset.univ.erase f, (r t).1

theorem checksum_update (r : Row) (f : Color) (z : Slot) :
    checksum (Function.update r f z) = rest r f + z.1 := by
  unfold checksum
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ f), Function.update_self]
  congr 1
  apply Finset.sum_congr rfl
  intro t ht
  rw [Function.update_of_ne (Finset.mem_erase.mp ht).1]

/-- There are four distinct copies of the one residue needed to restore checksum `e`. -/
def newSlot (r : Row) (f e : Color) (k : Fin 4) : Slot := (e - rest r f, k)

def repair (r : Row) (f e : Color) (k : Fin 4) : Row := Function.update r f (newSlot r f e k)

@[simp] theorem checksum_repair (r : Row) (f e : Color) (k : Fin 4) :
    checksum (repair r f e k) = e := by
  rw [repair, checksum_update]
  change rest r f + (e - rest r f) = e
  abel

/- A fan of four legal physical edges at every shape. -/

def Move (l : Fin 3) (src dst : Finset Bit) : Prop :=
  ((l = 0) ∧ ∃ j, (j,false) ∉ src ∧ (j,true) ∉ src ∧ dst = insert (j,true) (insert (j,false) src)) ∨
  ((l ≠ 0) ∧ ∃ b ∈ src, dst = src.erase b)

structure Fan (m : Finset Bit) (l : Fin 3) where
  next : Fin 4 → State
  inj : Function.Injective next
  moves : ∀ k, Move l m (next k).val

/-- Separate absent indices give separate masks when we fill one pair. -/
def addFan (m : Finset Bit) (key : Fin 4 → Idx) (hi : Function.Injective key)
    (absent : ∀ k b, (key k,b) ∉ m)
    (legal : ∀ k, ∃ q : Shape, ∃ s : Sign, insert (key k,true) (insert (key k,false) m) = q.mask s) :
    Fan m 0 where
  next k := ⟨_, legal k⟩
  inj := by
    intro i j he
    have h := congrArg (fun z : State => z.val) he
    change insert (key i,true) (insert (key i,false) m) = insert (key j,true) (insert (key j,false) m) at h
    have hm : (key i,true) ∈ insert (key i,true) (insert (key i,false) m) := Finset.mem_insert_self ..
    rw [h] at hm
    exact hi (by simpa [absent i true] using hm)
  moves k := Or.inl ⟨rfl, key k, absent k false, absent k true, rfl⟩

/-- Separate present bits give separate masks after erasure. -/
def delFan (m : Finset Bit) (l : Fin 3) (hl : l ≠ 0) (key : Fin 4 → Bit) (hi : Function.Injective key)
    (present : ∀ k, key k ∈ m) (legal : ∀ k, ∃ q : Shape, ∃ s : Sign, m.erase (key k) = q.mask s) :
    Fan m l where
  next k := ⟨_, legal k⟩
  inj := fun i _ he => hi ((m.erase_inj (present i)).mp (congrArg (fun z : State => z.val) he))
  moves k := Or.inr ⟨hl, key k, present k, rfl⟩

/-- At level A, fill the vacancy in one of the four non-checksum colors. -/
def aFan (r : Row) (s : Sign) : Fan ((Shape.a r).mask s) 0 := by
  let g := (checksum r).succAbove
  let key : Fin 4 → Idx := fun k => pos r (g k)
  refine addFan _ key (fun _ _ h => Fin.succAbove_right_injective ((pos_inj r).mp h)) ?_ ?_
  · intro k b
    simp [key, g, Fin.succAbove_ne]
  · intro k
    refine ⟨.c r (g k) (Fin.succAbove_ne _ _), s, ?_⟩
    rw [mask_a, mask_c, encode_add]

/-- At level B, erase a signed singleton in color `f`, choosing its new vacancy by checksum. -/
def bFan (r : Row) (f e : Color) (hne : e ≠ f) (s : Sign) : Fan ((Shape.b r f e hne).mask s) 1 := by
  let a : Fin 4 → Idx := fun k => (f,newSlot r f e k)
  let key : Fin 4 → Bit := fun k => (a k, s (a k))
  refine delFan _ 1 (by decide) key (fun _ _ h => congrArg (fun x : Bit => x.1.2.2) h) ?_ ?_
  · intro k
    change (a k, s (a k)) ∈ (Shape.b r f e hne).mask s
    rw [mask_b, mem_encode]
    refine Or.inr ⟨?_, rfl⟩
    change (f,newSlot r f e k) ∉ (holes r).erase (pos r f)
    rw [mem_erase_hole]
    simp
  · intro k
    refine ⟨.a (repair r f e k), s, ?_⟩
    have he : pos (repair r f e k) e = pos r e := by simp [pos, repair, Function.update_of_ne hne]
    rw [mask_a, mask_b, checksum_repair, he, repair, holes_update]
    exact encode_drop _ _ _ _ (by simp [a, pos, Ne.symm hne])

/-- Erasing either bit at vacancy `f` leaves a B shape, with opposite sign there. -/
theorem break_legal (m : Finset Bit) (r : Row) (f e : Color) (hne : e ≠ f) (s : Sign) (b : Bool)
    (hm : m = encode (holes r) {pos r f, pos r e} s) :
    ∃ q : Shape, ∃ u : Sign, m.erase (pos r f,b) = q.mask u := by
  refine ⟨.b r f e hne, Function.update s (pos r f) (!b), ?_⟩
  rw [hm, mask_b]
  exact encode_break _ _ _ _ _ (by simp [Ne.symm hne])

/-- At level C, the two full pairs provide four separate choices of a bit to erase. -/
noncomputable def cFan (r : Row) (g : Color) (hne : g ≠ checksum r) (s : Sign) :
    Fan ((Shape.c r g hne).mask s) 2 := by
  let cut : Finset Bit := ({pos r g, pos r (checksum r)} : Finset Idx) ×ˢ Finset.univ
  have hcard : cut.card = 4 := by simp [cut, hne]
  let label : Fin 4 ≃ ↥cut := (Finset.equivFinOfCardEq hcard).symm
  have present (x : Bit) (hx : x ∈ cut) : x ∈ (Shape.c r g hne).mask s := by
    obtain ⟨j,b⟩ := x
    rw [mask_c, mem_encode]
    exact Or.inl (Finset.mem_product.mp hx).1
  have legal (x : Bit) (hx : x ∈ cut) :
      ∃ q : Shape, ∃ u : Sign, ((Shape.c r g hne).mask s).erase x = q.mask u := by
    obtain ⟨j,b⟩ := x
    have hj : j = pos r g ∨ j = pos r (checksum r) := by
      simpa using (Finset.mem_product.mp hx).1
    rcases hj with rfl | rfl
    · exact break_legal _ r g (checksum r) hne.symm s b (mask_c ..)
    · exact break_legal _ r (checksum r) g hne s b (by rw [mask_c, Finset.pair_comm])
  exact delFan _ 2 (by decide) (fun k => (label k).val) (Subtype.val_injective.comp label.injective)
    (fun k => present _ (label k).property) (fun k => legal _ (label k).property)

noncomputable def Shape.fan (q : Shape) (s : Sign) : Fan (q.mask s) q.lev :=
  match q with
  | .a r => aFan r s
  | .b r f e h => bFan r f e h s
  | .c r g h => cFan r g h s

end Vacancy

/-- The checksum construction as an abstract configuration. All choices of shape
witnesses are made *after* identifying states by their actual selected bits. -/
noncomputable def theCfg : ConfigData Idx State where
  sel i := i.val
  sel_inj := Subtype.val_injective
  lev i := i.shape.lev
  count := 97
  cards i := by rw [i.eq_mask]; exact i.shape.card_mask i.signs
  var i := i.shape.var
  fixedFull i := i.shape.fixed
  full_eq i := by rw [i.eq_mask]; exact i.shape.full_mask i.signs
  var_not_mem i := i.shape.var_not_mem
  fixedFull_eq i j hl hs := by
    rw [i.eq_mask, j.eq_mask] at hs
    exact Vacancy.Shape.fixed_eq hl hs
  next i := (i.shape.fan i.signs).next
  inj_next i := (i.shape.fan i.signs).inj
  moves i k := by
    change Vacancy.Move i.shape.lev i.val ((i.shape.fan i.signs).next k).val
    rw [i.eq_mask]
    exact (i.shape.fan i.signs).moves k

/-- An existential version, without committing downstream users to a representation of states. -/
theorem nonempty_cfg :
    ∃ (J E : Type) (fJ : Fintype J) (fE : Fintype E) (dJ : DecidableEq J) (dE : DecidableEq E),
      Nonempty E ∧ Nonempty (@ConfigData J E fJ fE dJ dE) :=
  ⟨Idx, State, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ⟨theCfg⟩⟩

end E97
