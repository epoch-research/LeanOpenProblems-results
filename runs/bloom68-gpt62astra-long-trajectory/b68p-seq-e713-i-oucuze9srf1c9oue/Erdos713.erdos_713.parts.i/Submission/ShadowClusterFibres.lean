import Submission.ShadowClusterOpen

/-! Unconditional pair marginals on actual open quartets. Fixing two
diagonal points leaves a free corner and two bounded line positions; the
fourth corner is recovered as a meet. No independence of diagonals is used. -/
namespace Shadow713.Trace.Cluster.Quartet
open Finset Function Pencil
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {P L : Type*} [Fintype P] [Fintype L] {I : P → L → Prop}

section Read
variable {q t : Corner → P} (w : Open I q) (v : Open I t) {D : ℕ}

def digit (hl : ∀ l, degree (dual I) l ≤ D) (z : Corner) (d : Axis) := number hl (mateOn w z d)

omit [Fintype P] [Fintype L] in
theorem read_side (lin : LinearChart I) {z : Corner} {d : Axis} (hz : q z = t z) (ha : w.anchor d = v.anchor d) :
    atL w z d = atL v z d := lin (apart w z d) (w.cornerOn _ _) (w.anchorOn _ _) (hz ▸ v.cornerOn _ _) (ha ▸ v.anchorOn _ _)

omit [Fintype L] in
theorem read_step (lin : LinearChart I) (hl : ∀ l, degree (dual I) l ≤ D) {z : Corner} {d : Axis}
    (hz : q z = t z) (ha : w.anchor d = v.anchor d) (hh : digit w hl z d = digit v hl z d) : q (step d z) = t (step d z) :=
  number_inj (read_side w v lin hz ha) (hl := hl) (hp := mateOn w z d) (hq := mateOn v z d) hh

omit [Fintype P] [Fintype L] in
theorem read_meet (lin : LinearChart I) {z : Corner} {d e : Axis} (hde : d ≠ e)
    (hd : atL w z d = atL v z d) (he : atL w z e = atL v z e) : q z = t z :=
  LinearChart.dual lin (adjacent_ne w z hde) (w.cornerOn _ _) (w.cornerOn _ _) (hd ▸ v.cornerOn _ _) (he ▸ v.cornerOn _ _)

end Read

section Encode
variable {D : ℕ} (lin : LinearChart I) (hl : ∀ l, degree (dual I) l ≤ D) (hn : Fintype.card P ≤ D^2)
variable {s : Finset (Corner → P)} {E : Finset (P × P)} (w : ∀ x : s, Open I x.val)
variable (key : s → P × P) (hm : ∀ x, key x ∈ E)

include hn hm in
private theorem cc {z t : Corner} (ht : z ≠ t) (read : ∀ x y, key x = key y → x.val z = y.val z ∧ x.val t = y.val t) : s.card ≤ E.card*D^4 := by
  obtain he|⟨d,rfl⟩ := steps z t
  · exact (ht he.symm).elim
  let u := step (other d) z
  refine (charge s E key hm (fun x ↦ (x.val u,x.val (step d u))) ?_).trans (Nat.mul_le_mul_left _ ?_)
  · intro x y h hh; obtain ⟨a,b⟩ := read x y h; funext i
    rcases cover_corners d (other d) (ne_other d) z i with rfl|rfl|rfl|rfl
    exacts [a,b,congrArg Prod.fst hh,congrArg Prod.snd hh]
  · rw [Fintype.card_prod]; exact (Nat.mul_le_mul hn hn).trans_eq (by ring)

omit [Fintype L] in
include lin hl hn hm in
private theorem ca (z : Corner) (d : Axis) (read : ∀ x y, key x = key y → x.val z = y.val z ∧ (w x).anchor d = (w y).anchor d) :
    s.card ≤ E.card*D^4 := by
  let u := step (other d) z
  let aux (x : ↥s) := (x.val u,digit (w x) hl z d,digit (w x) hl u d)
  refine (charge s E key hm aux ?_).trans (Nat.mul_le_mul_left _ ?_)
  · intro x y h hh; obtain ⟨hz,ha⟩ := read x y h
    have hu := congrArg (fun a : P × Fin D × Fin D ↦ a.1) hh
    funext i; rcases cover_corners d (other d) (ne_other d) z i with rfl|rfl|rfl|rfl
    · exact hz
    · exact read_step (w x) (w y) lin hl hz ha (congrArg (fun a : P × Fin D × Fin D ↦ a.2.1) hh)
    · exact hu
    · exact read_step (w x) (w y) lin hl hu ha (congrArg (fun a : P × Fin D × Fin D ↦ a.2.2) hh)
  · simp only [Fintype.card_prod,Fintype.card_fin]; exact (Nat.mul_le_mul_right _ hn).trans_eq (by ring)

omit [Fintype L] in
include lin hl hn hm in
private theorem aa {d e : Axis} (hde : d ≠ e) (read : ∀ x y, key x = key y → (w x).anchor d = (w y).anchor d ∧ (w x).anchor e = (w y).anchor e) :
    s.card ≤ E.card*D^4 := by
  let z : Corner := (false,false)
  let aux (x : ↥s) := (x.val z,digit (w x) hl z d,digit (w x) hl z e)
  refine (charge s E key hm aux ?_).trans (Nat.mul_le_mul_left _ ?_)
  · intro x y h hh; obtain ⟨hu,hv⟩ := read x y h
    have hz := congrArg (fun a : P × Fin D × Fin D ↦ a.1) hh
    have hb := read_step (w x) (w y) lin hl hz hu (congrArg (fun a : P × Fin D × Fin D ↦ a.2.1) hh)
    have hc := read_step (w x) (w y) lin hl hz hv (congrArg (fun a : P × Fin D × Fin D ↦ a.2.2) hh)
    funext i; rcases cover_corners d e hde z i with rfl|rfl|rfl|rfl
    · exact hz
    · exact hb
    · exact hc
    · apply read_meet (w x) (w y) lin hde
      · simpa only [atL,slot_step] using read_side (w x) (w y) lin hc hu
      · rw [step_comm d e]; simpa only [atL,slot_step] using read_side (w x) (w y) lin hb hv
  · simp only [Fintype.card_prod,Fintype.card_fin]; exact (Nat.mul_le_mul_right _ hn).trans_eq (by ring)
end Encode

abbrev Role := Corner ⊕ Axis

def pt {q : Corner → P} (w : Open I q) : Role → P := Sum.elim q w.anchor

def pairLoss (I : P → L → Prop) (E : Finset (P × P)) (a b : Role) :=
  univ.filter fun q : Corner → P ↦ a ≠ b ∧ ∃ w : Open I q, (pt w a,pt w b) ∈ E

omit [Fintype L] in
theorem pair_cost {D : ℕ} (lin : LinearChart I) (hl : ∀ l, degree (dual I) l ≤ D) (hP : Fintype.card P ≤ D^2)
    (E : Finset (P × P)) (a b : Role) : (pairLoss I E a b).card ≤ E.card*D^4 := by
  by_cases hn : a=b
  · simp [pairLoss,hn]
  let s := pairLoss I E a b
  choose w hmem using fun x : ↥s ↦ (mem_filter.mp x.property).2.2
  let key (x : ↥s) := (pt (w x) a,pt (w x) b)
  have read (x y : ↥s) (h : key x = key y) : pt (w x) a = pt (w y) a ∧ pt (w x) b = pt (w y) b := Prod.mk.inj h
  rcases a with z|d <;> rcases b with t|e
  · exact cc hP key hmem (fun he ↦ hn (congrArg Sum.inl he)) read
  · exact ca lin hl hP w key hmem z e read
  · exact ca lin hl hP w key hmem t d (fun x y h ↦ (read x y h).symm)
  · exact aa lin hl hP w key hmem (fun he ↦ hn (congrArg Sum.inr he)) read

/-- The statistic requested by Pencil: count quartets with no successful
presentation; neither the open witness nor the final diagram is assumed
unique. The exception on point pairs is ordered. -/
theorem failure_budget_except {D : ℕ} (lin : LinearChart I) (hl : ∀ l, degree (dual I) l ≤ D) (hP : Fintype.card P ≤ D^2)
    (E : Finset (P × P)) (skip : Finset (Corner → P)) (close : ∀ (q : Corner → P) (w : Open I q), q ∉ skip →
      (∀ a b, a ≠ b → (pt w a,pt w b) ∉ E) → Nonempty (Diagram I q)) :
    failures I ≤ 6*((covered I)ᶜ.card*(Fintype.card P)^2) + 4*(Fintype.card L*(Fintype.card P*D^3)) +
      3*((covered (dual I))ᶜ.card*D^4) + 49*(E.card*D^4) + skip.card := by
  let Q (t : Role × Role) := pairLoss I E t.1 t.2
  have sub : (univ.filter fun q : Corner → P ↦ ¬Nonempty (Diagram I q)) ⊆ (unopened I ∪ univ.biUnion Q) ∪ skip := by
    intro q hq; by_cases hs : q ∈ skip
    · exact mem_union_right _ hs
    apply mem_union_left; by_cases hw : Nonempty (Open I q)
    · obtain ⟨w⟩ := hw; by_contra hn
      exact (mem_filter.mp hq).2 (close q w hs fun a b hab hm ↦ hn (mem_union_right _ (mem_biUnion.mpr ⟨(a,b),mem_univ _,mem_filter.mpr ⟨mem_univ _,hab,w,hm⟩⟩)))
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hw⟩)
  have hc := union_cost Q (fun t ↦ pair_cost lin hl hP E t.1 t.2)
  simp only [Role,Fintype.card_prod,Fintype.card_sum,Fintype.card_bool,card_axis] at hc
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add (unopened_cost hl) hc)) _))

end
end Shadow713.Trace.Cluster.Quartet
