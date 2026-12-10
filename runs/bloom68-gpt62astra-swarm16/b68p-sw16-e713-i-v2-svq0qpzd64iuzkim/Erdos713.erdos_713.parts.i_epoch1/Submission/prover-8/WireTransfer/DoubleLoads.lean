import Submission.WireTransfer.GeoBase

/-! # Determinacy and finite loads for raw double steps

All cardinalities count actual stars or `Double` records, not just endpoint pairs.
All label comparisons, including point-versus-line comparisons, are in `P`.
The relation need not be symmetric, loopless, or a projective plane.
-/

namespace Erdos713.WGeo

variable {P : Type*} {R S : P → P → Prop} {q : ℕ}

@[simp] theorem natCard_track : Nat.card Track = 4 := by simp [Track]
@[simp] theorem natCard_pos : Nat.card Pos = 5 := by simp [Pos, Track]

namespace Star

@[simp] theorem lab_mem_labels (a : Star R) (p : Pos) : a.lab p ∈ a.labels :=
  (mem_labels _ _).2 ⟨p, rfl⟩

@[simp] theorem c_mem_labels (a : Star R) : a.c ∈ a.labels := a.lab_mem_labels none

@[simp] theorem leaf_mem_labels (a : Star R) (i : Track) : a.leaf i ∈ a.labels :=
  a.lab_mem_labels (some i)

@[simp] theorem card_labels (a : Star R) : a.labels.card = 5 := by
  classical
  rw [labels, Finset.card_image_of_injective _ a.lab.injective, Finset.card_univ,
    ← Nat.card_eq_fintype_card]
  exact natCard_pos

theorem apart_iff_disjoint_labels (a : Star R) (b : Star S) :
    a.Apart b ↔ Disjoint a.labels b.labels := by
  rw [Finset.disjoint_left]
  constructor
  · intro h z haz hbz
    obtain ⟨i, hi⟩ := (mem_labels _ _).mp haz
    obtain ⟨j, hj⟩ := (mem_labels _ _).mp hbz
    exact h i j (hi.trans hj.symm)
  · intro h i j e
    exact h (a.lab_mem_labels i) (e ▸ b.lab_mem_labels j)

/-- A label hit restricts the center in the *original* label type. -/
theorem center_eq_or_incident (a : Star R) {z : P} (hz : z ∈ a.labels) : a.c = z ∨ R z a.c := by
  obtain ⟨i, rfl⟩ := (mem_labels _ _).mp hz
  cases i with
  | none => exact Or.inl rfl
  | some i => exact Or.inr (a.flag i)

/-- Recording the four leaves at a fixed center. The ordinary embedding in
`Star` in particular forces four distinct incident labels. -/
def incidentLeaves (a : Star R) : Track ↪ {p // R p a.c} where
  toFun i := ⟨a.leaf i, a.flag i⟩
  inj' _ _ e := Option.some.inj (a.lab.injective (congrArg Subtype.val e))

theorem four_le_cap [Finite P] (h : DegreeBound R q) (a : Star R) : 4 ≤ q :=
  natCard_track ▸ (Finite.card_le_of_embedding a.incidentLeaves).trans (h a.c)

/-- The load of one center is bounded by the fourth power of its actual degree. -/
theorem card_center_fiber_le [Finite P] (r : P) :
    Nat.card {a : Star R // a.c = r} ≤ Nat.card {p // R p r} ^ 4 := by
  let read (a : {a : Star R // a.c = r}) (i : Track) : {p // R p r} :=
    ⟨a.val.leaf i, (congrArg (R (a.val.leaf i)) a.property).mp (a.val.flag i)⟩
  refine (Nat.card_le_card_of_injective read ?_).trans_eq (by rw [Nat.card_fun, natCard_track])
  intro a b e
  apply Subtype.ext
  apply Star.ext
  rintro (_ | i)
  · exact a.property.trans b.property.symm
  · exact congrArg Subtype.val (congrFun e i)

/-- At most `N * q^4` stars, with no square-freeness or dual cap needed. -/
theorem card_le [Finite P] (h : DegreeBound R q) : Nat.card (Star R) ≤ Nat.card P * q^4 := by
  classical
  let := Fintype.ofFinite P
  calc
    _ = ∑ r : P, Nat.card {a : Star R // a.c = r} :=
      (Nat.card_congr (Equiv.sigmaFiberEquiv (fun a : Star R => a.c)).symm).trans Nat.card_sigma
    _ ≤ ∑ _ : P, q^4 := Finset.sum_le_sum fun r _ => (card_center_fiber_le r).trans
      (Nat.pow_le_pow_left (h r) _)
    _ = _ := by simp [Nat.card_eq_fintype_card]

end Star

namespace Turn

variable {a a' : Star R} {b b' : Star (dual R)}

/-- Reverse a valid turn, interpreting the relation dually. -/
theorem flip (t : Turn a b) : Turn (R := dual R) b a := ⟨t.link, t.apart.symm⟩

/-- The new track is exactly the join of the old track and the new center.
Only an actual turn is assumed; there is no total join operation. -/
theorem right_leaf_eq_iff (t : Turn a b) (sf : SquareFree R) (i : Track) (l : P) :
    b.leaf i = l ↔ R (a.leaf i) l ∧ R b.c l := by
  constructor
  · rintro rfl
    exact ⟨t.link i, b.flag i⟩
  · rintro ⟨h₁, h₂⟩
    exact (sf (t.link i) h₁ (b.flag i) h₂).resolve_left (t.apart (some i) none)

/-- Dual version: recovering an old track as the unique meet. -/
theorem left_leaf_eq_iff (t : Turn a b) (sf : SquareFree R) (i : Track) (p : P) :
    a.leaf i = p ↔ R p (b.leaf i) ∧ R p a.c :=
  t.flip.right_leaf_eq_iff sf.dual i p

/-- If the whole source is known, equality of target centers suffices. -/
theorem right_eq_iff_center_eq (t : Turn a b) (u : Turn a' b') (sf : SquareFree R)
    (ha : a = a') : b = b' ↔ b.c = b'.c := by
  subst a'
  refine ⟨fun e => congrArg Star.c e, fun hc => Star.ext ?_⟩
  rintro (_ | i)
  · exact hc
  · exact (t.right_leaf_eq_iff sf i _).2 ⟨u.link i, hc.symm ▸ b'.flag i⟩

/-- If the whole target is known, equality of source centers suffices. -/
theorem left_eq_iff_center_eq (t : Turn a b) (u : Turn a' b') (sf : SquareFree R)
    (hb : b = b') : a = a' ↔ a.c = a'.c :=
  t.flip.right_eq_iff_center_eq u.flip sf.dual hb

/-- There is at most one next star per new center. -/
theorem card_right_le [Finite P] (sf : SquareFree R) (a : Star R) :
    Nat.card {b // Turn a b} ≤ Nat.card P :=
  Nat.card_le_card_of_injective (fun b : {b // Turn a b} => b.val.c)
    (fun x y e => Subtype.ext ((x.property.right_eq_iff_center_eq y.property sf rfl).2 e))

/-- For a hit at a fixed ordinary label `z`, even the possible center `z`
fits in the degree budget: if a source leaf is incident to `z`, reserve its
place among the neighbors (apartness forbids using it as the new center).
If no such leaf exists, only center `z` can produce a hit. -/
theorem card_right_hit_le_local [Finite P] (sf : SquareFree R) (a : Star R) (z : P) :
    Nat.card {b // Turn a b ∧ z ∈ b.labels} ≤ max 1 (Nat.card {u // R u z}) := by
  let t : Set P := {u | R u z}
  have count (s : Set P) (h : ∀ b, Turn a b → z ∈ b.labels → b.c ∈ s) :
      Nat.card {b // Turn a b ∧ z ∈ b.labels} ≤ s.ncard :=
    Set.ncard_le_ncard_of_injOn (s := {b | Turn a b ∧ z ∈ b.labels}) Star.c
      (fun b hb => h b hb.1 hb.2)
      (fun _ hx _ hy e => (hx.1.right_eq_iff_center_eq hy.1 sf rfl).2 e)
  by_cases he : ∃ i, R (a.leaf i) z
  · obtain ⟨i, hi⟩ := he
    calc
      _ ≤ (insert z (t \ {a.leaf i})).ncard := count _ fun b hb hz =>
        (b.center_eq_or_incident hz).elim Or.inl (fun e => Or.inr ⟨e, (hb.apart (some i) none).symm⟩)
      _ ≤ (t \ {a.leaf i}).ncard + 1 := Set.ncard_insert_le _ _
      _ = t.ncard := Set.ncard_sdiff_singleton_add_one (show a.leaf i ∈ t from hi)
      _ ≤ _ := le_max_right 1 _
  · calc
      _ ≤ ({z} : Set P).ncard := count _ (by
        intro b hb hz
        obtain ⟨_ | i, e⟩ := (Star.mem_labels _ _).mp hz
        · exact e
        · exact (he ⟨i, e ▸ hb.link i⟩).elim)
      _ = 1 := Set.ncard_singleton _
      _ ≤ _ := le_max_left _ _

/-- One-step ordinary hit load is at most `q`, also for hits of the center. -/
theorem card_right_hit_le [Finite P] (sf : SquareFree R) (h : DegreeBound R q)
    (a : Star R) (z : P) : Nat.card {b // Turn a b ∧ z ∈ b.labels} ≤ q :=
  (card_right_hit_le_local sf a z).trans (max_le ((by decide : 1 ≤ 4).trans (a.four_le_cap h)) (h z))

end Turn

namespace Double

/-- Reverse the order of the two endpoint stars, keeping the entire middle state. -/
def swapEnds (d : Double R) : Double R := ⟨d.C, d.M, d.A, d.cm, d.am, d.ac.symm⟩

@[simp] theorem swapEnds_A (d : Double R) : d.swapEnds.A = d.C := rfl
@[simp] theorem swapEnds_M (d : Double R) : d.swapEnds.M = d.M := rfl
@[simp] theorem swapEnds_C (d : Double R) : d.swapEnds.C = d.A := rfl
@[simp] theorem swapEnds_swapEnds (d : Double R) : d.swapEnds.swapEnds = d := rfl

/-- Count from either endpoint without a multiplicity factor. -/
theorem card_swapEnds (p : Double R → Prop) : Nat.card {d : Double R // p d.swapEnds} = Nat.card {d // p d} :=
  Nat.card_congr ⟨fun d => ⟨d.val.swapEnds, d.property⟩, fun d => ⟨d.val.swapEnds, d.property⟩,
    fun _ => rfl, fun _ => rfl⟩

/-- With the left endpoint fixed the code is `(middle center, right center)`. -/
theorem ext_of_left_centers (sf : SquareFree R) {d e : Double R} (hA : d.A = e.A)
    (hM : d.M.c = e.M.c) (hC : d.C.c = e.C.c) : d = e := by
  have em := (d.am.right_eq_iff_center_eq e.am sf hA).2 hM
  exact Double.ext hA em ((d.cm.left_eq_iff_center_eq e.cm sf em).2 hC)

/-- The symmetric two-center code for a fixed right endpoint. -/
theorem ext_of_right_centers (sf : SquareFree R) {d e : Double R} (hC : d.C = e.C)
    (hM : d.M.c = e.M.c) (hA : d.A.c = e.A.c) : d = e :=
  congrArg swapEnds (ext_of_left_centers (d := d.swapEnds) (e := e.swapEnds) sf hC hM hA)

section Counts

variable [Finite P]

/-- A fixed-end subpopulation whose two free centers lie in `s` has size at most `s.ncard`. -/
theorem card_left_restricted_le (sf : SquareFree R) (a : Star R) {p : Double R → Prop}
    (s : Set (P × P)) (h : ∀ d, p d → d.A = a ∧ (d.M.c, d.C.c) ∈ s) :
    Nat.card {d // p d} ≤ s.ncard :=
  Set.ncard_le_ncard_of_injOn (s := p) (fun d => (d.M.c, d.C.c)) (fun d hd => (h d hd).2)
    (fun x hx y hy e => ext_of_left_centers sf ((h x hx).1.trans (h y hy).1.symm)
      (congrArg Prod.fst e) (congrArg Prod.snd e))

/-- On a right fiber the free pair is `(middle center, left center)`. -/
theorem card_right_restricted_le (sf : SquareFree R) (c : Star R) {p : Double R → Prop}
    (s : Set (P × P)) (h : ∀ d, p d → d.C = c ∧ (d.M.c, d.A.c) ∈ s) :
    Nat.card {d // p d} ≤ s.ncard :=
  Set.ncard_le_ncard_of_injOn (s := p) (fun d => (d.M.c, d.A.c)) (fun d hd => (h d hd).2)
    (fun x hx y hy e => ext_of_right_centers sf ((h x hx).1.trans (h y hy).1.symm)
      (congrArg Prod.fst e) (congrArg Prod.snd e))

theorem card_left_fiber_le (sf : SquareFree R) (a : Star R) :
    Nat.card {d : Double R // d.A = a} ≤ (Nat.card P)^2 := by
  simpa [pow_two] using card_left_restricted_le sf a (p := fun d => d.A = a) Set.univ
    (fun _ e => ⟨e, Set.mem_univ _⟩)

theorem card_right_fiber_le (sf : SquareFree R) (c : Star R) :
    Nat.card {d : Double R // d.C = c} ≤ (Nat.card P)^2 := by
  simpa [pow_two] using card_right_restricted_le sf c (p := fun d => d.C = c) Set.univ
    (fun _ e => ⟨e, Set.mem_univ _⟩)

/-- Count an arbitrary subset of a left fiber by its two consecutive turns.
The second bound is conditional on the actual middle star. -/
theorem card_left_by_turns_le (a : Star R) {p : Double R → Prop}
    (mid : Star (dual R) → Prop) (last : Star (dual R) → Star R → Prop) {k l : ℕ}
    (h : ∀ d, p d → d.A = a ∧ mid d.M ∧ last d.M d.C)
    (hm : Nat.card {b // Turn a b ∧ mid b} ≤ k)
    (hc : ∀ b, mid b → Nat.card {c // Turn (R := dual R) b c ∧ last b c} ≤ l) :
    Nat.card {d // p d} ≤ k*l := by
  classical
  let B := {b // Turn a b ∧ mid b}
  let C (b : B) := {c // Turn (R := dual R) b.val c ∧ last b.val c}
  let enc (d : {d // p d}) : Σ b : B, C b :=
    ⟨⟨d.val.M, (h d.val d.property).1 ▸ d.val.am, (h d.val d.property).2.1⟩,
      ⟨d.val.C, d.val.cm.flip, (h d.val d.property).2.2⟩⟩
  let := Fintype.ofFinite B
  calc
    _ ≤ Nat.card (Σ b : B, C b) := Nat.card_le_card_of_injective enc (fun x y e =>
      Subtype.ext (Double.ext ((h x.val x.property).1.trans (h y.val y.property).1.symm)
        (congrArg (fun w : Σ b : B, C b => w.1.val) e) (congrArg (fun w : Σ b : B, C b => w.2.val) e)))
    _ = ∑ b : B, Nat.card (C b) := Nat.card_sigma
    _ ≤ ∑ _ : B, l := Finset.sum_le_sum fun b _ => hc b.val b.property.2
    _ = Nat.card B * l := by simp [Nat.card_eq_fintype_card]
    _ ≤ _ := Nat.mul_le_mul_right _ hm

/-- At a fixed left endpoint, forcing a hit anywhere in the middle costs at most `N*q`.
Only the degree cap for points on a line is used. -/
theorem card_left_middle_hit_le (sf : SquareFree R) (hp : DegreeBound R q) (a : Star R) (z : P) :
    Nat.card {d : Double R // d.A = a ∧ z ∈ d.M.labels} ≤ Nat.card P * q := by
  rw [Nat.mul_comm]
  exact card_left_by_turns_le a (fun b => z ∈ b.labels) (fun _ _ => True)
    (fun _ h => ⟨h.1, h.2, trivial⟩) (Turn.card_right_hit_le sf hp a z)
    (fun b _ => by simpa only [and_true] using Turn.card_right_le sf.dual b)

/-- At a fixed left endpoint, forcing a hit in the opposite state also costs `N*q`:
choose the middle first, then bound the hit load of the second (dual) turn. -/
theorem card_left_opposite_hit_le (sf : SquareFree R) (hl : DegreeBound (dual R) q) (a : Star R) (z : P) :
    Nat.card {d : Double R // d.A = a ∧ z ∈ d.C.labels} ≤ Nat.card P * q :=
  card_left_by_turns_le a (fun _ => True) (fun _ c => z ∈ c.labels)
    (fun _ h => ⟨h.1, trivial, h.2⟩) (by simpa only [and_true] using Turn.card_right_le sf a)
    (fun b _ => Turn.card_right_hit_le sf.dual hl b z)

theorem card_right_middle_hit_le (sf : SquareFree R) (hp : DegreeBound R q) (c : Star R) (z : P) :
    Nat.card {d : Double R // d.C = c ∧ z ∈ d.M.labels} ≤ Nat.card P * q :=
  (card_swapEnds (fun d : Double R => d.A = c ∧ z ∈ d.M.labels)).le.trans (card_left_middle_hit_le sf hp c z)

theorem card_right_opposite_hit_le (sf : SquareFree R) (hl : DegreeBound (dual R) q) (c : Star R) (z : P) :
    Nat.card {d : Double R // d.C = c ∧ z ∈ d.A.labels} ≤ Nat.card P * q :=
  (card_swapEnds (fun d : Double R => d.A = c ∧ z ∈ d.C.labels)).le.trans (card_left_opposite_hit_le sf hl c z)

/-- Combined hit load of the opposite state or the middle footprint; no charge
for merely hitting the prescribed endpoint itself. -/
theorem card_left_hit_le (sf : SquareFree R) (hp : DegreeBound R q) (hl : DegreeBound (dual R) q)
    (a : Star R) (z : P) : Nat.card {d : Double R // d.A = a ∧ (z ∈ d.C.labels ∨ z ∈ d.M.labels)} ≤
      2 * Nat.card P * q := by
  let s : Set (Double R) := {d | d.A = a ∧ z ∈ d.C.labels}
  let t : Set (Double R) := {d | d.A = a ∧ z ∈ d.M.labels}
  calc
    _ ≤ (s ∪ t).ncard := Set.ncard_le_ncard (by rintro d ⟨e, h | h⟩; exacts [Or.inl ⟨e,h⟩, Or.inr ⟨e,h⟩])
    _ ≤ s.ncard + t.ncard := Set.ncard_union_le _ _
    _ ≤ Nat.card P * q + Nat.card P * q := Nat.add_le_add (card_left_opposite_hit_le sf hl a z)
      (card_left_middle_hit_le sf hp a z)
    _ = _ := by ring

theorem card_right_hit_le (sf : SquareFree R) (hp : DegreeBound R q) (hl : DegreeBound (dual R) q)
    (c : Star R) (z : P) : Nat.card {d : Double R // d.C = c ∧ (z ∈ d.A.labels ∨ z ∈ d.M.labels)} ≤
      2 * Nat.card P * q :=
  (card_swapEnds (fun d : Double R => d.A = c ∧ (z ∈ d.C.labels ∨ z ∈ d.M.labels))).le.trans
    (card_left_hit_le sf hp hl c z)

end Counts
end Double
end Erdos713.WGeo
