import Submission.WireTransfer.GeoBase

/-! # Finite loads of singular four-track macros

A macro is counted with its entire raw double step, not just as a pair of
endpoints. The footprint for a label hit is `d.C`, not the rerouted `d.M`.
No completion of the incidence relation or total join/meet operation is used.
-/

namespace Erdos713.WGeo

variable {P : Type*} {R : P → P → Prop} {q : ℕ}

/-- A common line of two distinct points is forced, even when comparing
points presented by different expressions. Apply to the dual for meets. -/
private theorem common_unique (sf : SquareFree R) {a b a' b' l l' : P}
    (hne : a ≠ b) (ha : R a l) (hb : R b l) (ha' : R a' l') (hb' : R b' l')
    (ea : a = a') (eb : b = b') : l = l' := by
  subst a' b'
  exact (sf ha ha' hb hb').resolve_left hne

namespace Turn

variable {a a' : Star R} {b b' : Star (dual R)}

private theorem flipped (t : Turn a b) : Turn (R := dual R) b a := ⟨t.link, t.apart.symm⟩

/-- The ordered old leaves and the next center determine the whole next star. -/
theorem det_next_of_leaves (t : Turn a b) (t' : Turn a' b') (sf : SquareFree R)
    (ea : ∀ i, a.leaf i = a'.leaf i) (ev : b.c = b'.c) : b = b' := by
  apply Star.ext
  rintro (_ | i)
  · exact ev
  · exact common_unique sf (t.apart (some i) none) (t.link i) (b.flag i)
      (t'.link i) (b'.flag i) (ea i) ev

/-- Inverse determinacy also only needs the ordered leaves of the known star. -/
theorem det_prev_of_leaves (t : Turn a b) (t' : Turn a' b') (sf : SquareFree R)
    (eb : ∀ i, b.leaf i = b'.leaf i) (er : a.c = a'.c) : a = a' :=
  t.flipped.det_next_of_leaves t'.flipped sf.dual eb er

theorem det_next (t : Turn a b) (t' : Turn a' b') (sf : SquareFree R)
    (ea : a = a') (ev : b.c = b'.c) : b = b' :=
  t.det_next_of_leaves t' sf (fun i => congrArg (fun s => s.leaf i) ea) ev

theorem det_prev (t : Turn a b) (t' : Turn a' b') (sf : SquareFree R)
    (eb : b = b') (er : a.c = a'.c) : a = a' :=
  t.det_prev_of_leaves t' sf (fun i => congrArg (fun s => s.leaf i) eb) er

end Turn

namespace Macro

private theorem mid_on_axis (m : Macro R) : R m.d.M.c (m.B.leaf none) := by
  rw [← m.axis]
  exact m.d.M.flag none

private theorem start_on_axis (m : Macro R) : R (m.d.A.leaf none) (m.B.leaf none) := by
  rw [← m.axis]
  exact m.d.am.link none

private theorem zero_on_axis (m : Macro R) : R (m.d.C.leaf none) (m.B.leaf none) := by
  rw [← m.axis]
  exact m.d.cm.link none

/-- From the left endpoint and `V` we can recover the axis as `x₀ V`.
Ordinary endpoint apartness ensures these two defining points differ. -/
theorem axis_eq_of_left (sf : SquareFree R) {m n : Macro R}
    (ea : m.d.A = n.d.A) (ev : m.B.c = n.B.c) : m.B.leaf none = n.B.leaf none :=
  common_unique sf (m.ab (some none) none) m.start_on_axis (m.B.flag none)
    n.start_on_axis (n.B.flag none) (congrArg (fun a => a.leaf none) ea) ev

/-- The macro experiment has no hidden multiplicity over its input data. -/
theorem input_injective (sf : SquareFree R) : Function.Injective (input (R := R)) := by
  intro m n h
  have eg := congrArg Input.g h
  have ep := congrArg Input.pt h
  have eu := congrArg Input.U h
  have ev := congrArg Input.V h
  have er := congrArg Input.r h
  have ei : m.B.leaf none = n.B.leaf none := common_unique sf m.uv
    m.mid_on_axis (m.B.flag none) n.mid_on_axis (n.B.flag none) eu ev
  have eC : m.d.C = n.d.C := by
    apply Star.ext
    rintro (_ | (_ | i))
    · exact eg
    · exact common_unique sf.dual (m.cb.apart none (some none))
        (m.d.C.flag none) m.zero_on_axis (n.d.C.flag none) n.zero_on_axis eg ei
    · exact congrFun ep i
  have eM := m.d.cm.det_next n.d.cm sf eC eu
  exact Macro.ext (Double.ext (m.d.am.det_prev n.d.am sf eM er) eM eC)
    (m.cb.det_next n.cb sf eC ev)

/-- An input fiber may be empty (failed lookup); otherwise it is a singleton. -/
theorem card_input_fiber_le_one [Finite P] (sf : SquareFree R) (i : Input R) :
    Nat.card {m : Macro R // m.input = i} ≤ 1 :=
  Finite.card_le_one_iff_subsingleton.mpr ⟨fun m n => Subtype.ext <|
    input_injective sf (m.property.trans n.property.symm)⟩

/-- Every realized input fiber has exactly one element. -/
theorem card_input_fiber_eq_one (sf : SquareFree R) (m : Macro R) :
    Nat.card {n : Macro R // n.input = m.input} = 1 :=
  Nat.card_eq_one_iff_exists.mpr ⟨⟨m, rfl⟩, fun n => Subtype.ext (input_injective sf n.property)⟩

/-- For a fixed clean raw double the remaining choice is `V` on its axis.
In particular promoting bad doubles to macros costs at most `q` per double. -/
theorem card_promotions_le [Finite P] (sf : SquareFree R) (hp : DegreeBound R q) (d : Double R) :
    Nat.card {m : Macro R // m.d = d} ≤ q := by
  let f (t : {m : Macro R // m.d = d}) : {v // R v (d.M.leaf none)} :=
    ⟨t.val.B.c, by
      rw [← congrArg (fun e : Double R => e.M.leaf none) t.property, t.val.axis]
      exact t.val.B.flag none⟩
  apply (Nat.card_le_card_of_injective f ?_).trans (hp _)
  intro x y e
  have ed := x.property.trans y.property.symm
  exact Subtype.ext (Macro.ext ed (x.val.cb.det_next y.val.cb sf (congrArg Double.C ed)
    (congrArg Subtype.val e)))

section Codes

variable [Finite P]

/-- Number the points of each line separately. Equal numbers can be decoded
once equality of the lines has been established. -/
private noncomputable def pointCode (hp : DegreeBound R q) (l : P) : {p // R p l} ↪ Fin q :=
  (Finite.equivFin _).toEmbedding.trans (Fin.castLEEmb (hp l))

private noncomputable def midIndex (hp : DegreeBound R q) (m : Macro R) : Fin q :=
  pointCode hp (m.B.leaf none) ⟨m.d.M.c, m.mid_on_axis⟩

private theorem eq_of_pointCode (hp : DegreeBound R q) {u u' l l' : P} (hu : R u l) (hu' : R u' l')
    (el : l = l') (he : pointCode hp l ⟨u, hu⟩ = pointCode hp l' ⟨u', hu'⟩) : u = u' := by
  subst l'
  exact congrArg Subtype.val ((pointCode hp l).injective he)

/-- On a left fiber `(V,g,index of U on I)` determines the atom. -/
private theorem left_decode (sf : SquareFree R) (hp : DegreeBound R q) {m n : Macro R}
    (ea : m.d.A = n.d.A) (ep : (m.B.c, m.d.C.c) = (n.B.c, n.d.C.c))
    (ek : midIndex hp m = midIndex hp n) : m = n := by
  have ev := congrArg Prod.fst ep
  have eu := eq_of_pointCode hp m.mid_on_axis n.mid_on_axis (axis_eq_of_left sf ea ev) ek
  have eM := m.d.am.det_next n.d.am sf ea eu
  have eC := m.d.cm.det_prev n.d.cm sf eM (congrArg Prod.snd ep)
  exact Macro.ext (Double.ext ea eM eC) (m.cb.det_next n.cb sf eC ev)

/-- On a right fiber `(r,g,index of U on I)` determines the atom. -/
private theorem right_decode (sf : SquareFree R) (hp : DegreeBound R q) {m n : Macro R}
    (eb : m.B = n.B) (ep : (m.d.A.c, m.d.C.c) = (n.d.A.c, n.d.C.c))
    (ek : midIndex hp m = midIndex hp n) : m = n := by
  have eu := eq_of_pointCode hp m.mid_on_axis n.mid_on_axis
    (congrArg (fun b => b.leaf none) eb) ek
  have eC := m.cb.det_prev n.cb sf eb (congrArg Prod.snd ep)
  have eM := m.d.cm.det_next n.d.cm sf eC eu
  exact Macro.ext (Double.ext (m.d.am.det_prev n.d.am sf eM (congrArg Prod.fst ep)) eM eC) eb

end Codes

/-- Count a subpopulation by an injective code in `allowed × Fin q`. -/
private theorem count_codes {X K : Type*} [Finite K] {p : X → Prop} (f : X → K) (index : X → Fin q)
    (allowed : Set K) (ha : ∀ x, p x → f x ∈ allowed)
    (key : ∀ {x y}, p x → p y → f x = f y → index x = index y → x = y) :
    Nat.card {x // p x} ≤ allowed.ncard * q := by
  let enc (x : {x // p x}) : allowed × Fin q := (⟨f x.val, ha x.val x.property⟩, index x.val)
  refine (Nat.card_le_card_of_injective enc ?_).trans_eq (by simp)
  intro x y e
  exact Subtype.ext (key x.property y.property (congrArg (fun t : allowed × Fin q => t.1.val) e)
    (congrArg Prod.snd e))

/- A label hit in a star restricts its center: it is the label itself or
is incident to that label, in the appropriate orientation. -/
private def near (S : P → P → Prop) (z : P) : Set P := {z} ∪ {c | S z c}

private theorem center_near {S : P → P → Prop} (a : Star S) {z : P} (hz : z ∈ a.labels) :
    a.c ∈ near S z := by
  obtain ⟨i, e⟩ := (Star.mem_labels z a).mp hz
  cases i with
  | none => exact Or.inl e
  | some i => subst z; exact Or.inr (a.flag i)

private def hitPairs (S T : P → P → Prop) (z : P) : Set (P × P) :=
  (near S z ×ˢ Set.univ) ∪ (Set.univ ×ˢ near T z)

private theorem centers_hit {S T : P → P → Prop} (a : Star S) (b : Star T) {z : P}
    (hz : z ∈ a.labels ∨ z ∈ b.labels) : (a.c, b.c) ∈ hitPairs S T z :=
  hz.elim (fun h => Or.inl ⟨center_near a h, Set.mem_univ _⟩)
    (fun h => Or.inr ⟨Set.mem_univ _, center_near b h⟩)

private theorem hitPairs_budget (S T : P → P → Prop) (hS : DegreeBound (dual S) q)
    (hT : DegreeBound (dual T) q) (z : P) :
    (hitPairs S T z).ncard * q ≤ 4 * Nat.card P * q^2 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have near_bound (U : P → P → Prop) (hU : DegreeBound (dual U) q) : (near U z).ncard ≤ 2*q := by
    calc
      _ ≤ ({z} : Set P).ncard + {v | U z v}.ncard := Set.ncard_union_le _ _
      _ ≤ 1 + q := Nat.add_le_add (Set.ncard_singleton z).le (hU z)
      _ ≤ _ := by omega
  calc
    _ ≤ ((near S z ×ˢ (Set.univ : Set P)).ncard + ((Set.univ : Set P) ×ˢ near T z).ncard) * q :=
      Nat.mul_le_mul_right q (Set.ncard_union_le _ _)
    _ = ((near S z).ncard * Nat.card P + Nat.card P * (near T z).ncard) * q := by
      simp only [Set.ncard_prod, Set.ncard_univ]
    _ ≤ (2*q * Nat.card P + Nat.card P * (2*q)) * q := Nat.mul_le_mul_right q
      (Nat.add_le_add (Nat.mul_le_mul_right _ (near_bound S hS)) (Nat.mul_le_mul_left _ (near_bound T hT)))
    _ = _ := by ring

section Loads

variable [Finite P]

/-- Restricted counting form: on a fixed left fiber, any set of allowed pairs
of free centers `(V,g)` costs at most `q` per pair. -/
theorem card_left_restricted_le (sf : SquareFree R) (hp : DegreeBound R q) (a : Star R)
    {p : Macro R → Prop} (s : Set (P × P))
    (h : ∀ m, p m → m.d.A = a ∧ (m.B.c, m.d.C.c) ∈ s) : Nat.card {m // p m} ≤ s.ncard * q :=
  count_codes (fun m : Macro R => (m.B.c, m.d.C.c)) (midIndex hp) s (fun m hm => (h m hm).2)
    (fun {m n} hm hn => left_decode sf hp ((h m hm).1.trans (h n hn).1.symm))

/-- The corresponding free center pair from the right is `(r,g)`. -/
theorem card_right_restricted_le (sf : SquareFree R) (hp : DegreeBound R q) (b : Star (dual R))
    {p : Macro R → Prop} (s : Set (P × P))
    (h : ∀ m, p m → m.B = b ∧ (m.d.A.c, m.d.C.c) ∈ s) : Nat.card {m // p m} ≤ s.ncard * q :=
  count_codes (fun m : Macro R => (m.d.A.c, m.d.C.c)) (midIndex hp) s (fun m hm => (h m hm).2)
    (fun {m n} hm hn => right_decode sf hp ((h m hm).1.trans (h n hn).1.symm))

/-- Full degree, with multiplicities, at a prescribed left endpoint. -/
theorem card_left_fiber_le (sf : SquareFree R) (hp : DegreeBound R q) (a : Star R) :
    Nat.card {m : Macro R // m.d.A = a} ≤ (Nat.card P)^2 * q := by
  simpa [pow_two] using card_left_restricted_le sf hp a (p := fun m => m.d.A = a) Set.univ
    (fun _ hm => ⟨hm, Set.mem_univ _⟩)

/-- Full degree, with multiplicities, at a prescribed right endpoint. -/
theorem card_right_fiber_le (sf : SquareFree R) (hp : DegreeBound R q) (b : Star (dual R)) :
    Nat.card {m : Macro R // m.B = b} ≤ (Nat.card P)^2 * q := by
  simpa [pow_two] using card_right_restricted_le sf hp b (p := fun m => m.B = b) Set.univ
    (fun _ hm => ⟨hm, Set.mem_univ _⟩)

/-- At a fixed left endpoint, count atoms hitting the given ordinary label
anywhere in the opposite state `B` or in the footprint `d.C`. -/
theorem card_left_hit_le (sf : SquareFree R) (hp : DegreeBound R q) (hl : DegreeBound (dual R) q)
    (a : Star R) (z : P) :
    Nat.card {m : Macro R // m.d.A = a ∧ (z ∈ m.B.labels ∨ z ∈ m.d.C.labels)} ≤
      4 * Nat.card P * q^2 := by
  apply (card_left_restricted_le sf hp a (hitPairs (dual R) R z) ?_).trans
    (hitPairs_budget (dual R) R hp hl z)
  exact fun m hm => ⟨hm.1, centers_hit m.B m.d.C hm.2⟩

/-- At a fixed right endpoint, the opposite state is `d.A` and the footprint
is still `d.C`. Hits of center labels are included on the same footing as leaves. -/
theorem card_right_hit_le (sf : SquareFree R) (hp : DegreeBound R q) (hl : DegreeBound (dual R) q)
    (b : Star (dual R)) (z : P) :
    Nat.card {m : Macro R // m.B = b ∧ (z ∈ m.d.A.labels ∨ z ∈ m.d.C.labels)} ≤
      4 * Nat.card P * q^2 := by
  apply (card_right_restricted_le sf hp b (hitPairs R R z) ?_).trans (hitPairs_budget R R hl hl z)
  exact fun m hm => ⟨hm.1, centers_hit m.d.A m.d.C hm.2⟩

end Loads

end Macro

end Erdos713.WGeo
