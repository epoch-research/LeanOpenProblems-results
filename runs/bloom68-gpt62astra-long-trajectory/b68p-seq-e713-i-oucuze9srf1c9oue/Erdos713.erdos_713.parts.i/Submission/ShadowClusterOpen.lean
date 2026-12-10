import Submission.ShadowClusterLinear

/-! Pre-avoidance for ordinary ordered corners. No near-plane completion is
used: a missing opposite meet is charged with just its two actual lines. -/
namespace Shadow713.Trace.Cluster
open Finset Function Pencil
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace Quartet
variable {P L : Type*} [Fintype P] [Fintype L] {I : P → L → Prop}

def first : Axis → Bool → Corner
  | .row,b => (b,false)
  | .col,b => (false,b)
  | .symb,b => (false,b)

theorem end_cases : ∀ d b z, slot d z = b → z = first d b ∨ z = step d (first d b) := by decide
theorem first_slot : ∀ d b, slot d (first d b) = b := by decide
theorem steps : ∀ z t : Corner, t = z ∨ ∃ d, t = step d z := by decide
theorem step_ne : ∀ d z, step d z ≠ z := by decide
theorem step_comm : ∀ d e z, step d (step e z) = step e (step d z) := by decide
theorem opp_cases : ∀ d b z, z = first d b ∨ z = step d (first d b) ∨
    z = first d (!b) ∨ z = step d (first d (!b)) := by decide

def Sparse (I : P → L → Prop) (q : Corner → P) := ∀ z l, ¬∀ t, t ≠ z → I (q t) l

structure Open (I : P → L → Prop) (q : Corner → P) where
  side : Axis → Bool → L
  anchor : Axis → P
  cornerOn : ∀ z d, I (q z) (side d (slot d z))
  anchorOn : ∀ d b, I (anchor d) (side d b)
  sparse : Sparse I q

abbrev atL {q : Corner → P} (w : Open I q) (z : Corner) (d : Axis) := w.side d (slot d z)

omit [Fintype P] [Fintype L] in
theorem mateOn {q : Corner → P} (w : Open I q) (z : Corner) (d : Axis) : I (q (step d z)) (atL w z d) := by
  simpa only [atL,slot_step] using w.cornerOn (step d z) d

omit [Fintype P] [Fintype L] in
theorem apart {q : Corner → P} (w : Open I q) (z : Corner) (d : Axis) : q z ≠ w.anchor d := by
  intro he; apply w.sparse (step d z) (w.side d (!(slot d z)))
  intro t ht; by_cases hz : t=z
  · simpa only [hz,he] using w.anchorOn d (!(slot d z))
  · have eq : slot d t = !(slot d z) := (show ∀ d z t, t ≠ z → t ≠ step d z → slot d t = !(slot d z) by decide) d z t hz ht
    simpa only [eq] using w.cornerOn t d

omit [Fintype P] [Fintype L] in
theorem adjacent_ne {q : Corner → P} (w : Open I q) (z : Corner) {d e : Axis} (hn : d ≠ e) : atL w z d ≠ atL w z e := by
  intro eq; apply w.sparse (step d (step e z)) (atL w z d); intro t ht
  rcases cover_corners d e hn z t with rfl|rfl|rfl|rfl
  · exact w.cornerOn _ _
  · exact mateOn w _ _
  · rw [eq]; exact mateOn w _ _
  · exact (ht rfl).elim

/-- Numbering is local to the actual line. Equal numbers are compared only
once the lines have been recovered. -/
def number {D : ℕ} (hl : ∀ l, degree (dual I) l ≤ D) {l : L} {p : P} (hi : I p l) : Fin D :=
  (Fin.castLEEmb (by simpa only [degree,Fintype.card_coe] using hl l : Fintype.card ↥(neigh (dual I) l) ≤ D))
    (Fintype.equivFin _ ⟨p,(mem_neigh (I := dual I)).mpr hi⟩)

omit [Fintype L] in
theorem number_inj {D : ℕ} {hl : ∀ l, degree (dual I) l ≤ D} {l m : L} {p q : P} (he : l=m)
    {hp : I p l} {hq : I q m} (hh : number hl hp = number hl hq) : p=q := by
  subst m; unfold number at hh
  exact congrArg Subtype.val ((Fintype.equivFin _).injective ((Fin.castLEEmb _).injective hh))

theorem charge {X Y Z : Type*} [Fintype Z] (s : Finset X) (u : Finset Y) (key : s → Y)
    (hk : ∀ x, key x ∈ u) (aux : s → Z)
    (recover : ∀ x y, key x = key y → aux x = aux y → x.val = y.val) : s.card ≤ u.card * Fintype.card Z := by
  let f (x : s) : ↥u × Z := (⟨key x,hk x⟩,aux x)
  have hf : Injective f := fun x y he ↦ Subtype.ext (recover x y (congrArg (fun a : ↥u × Z ↦ a.1.val) he) (congrArg Prod.snd he))
  simpa only [Fintype.card_coe,Fintype.card_prod] using Fintype.card_le_of_injective f hf

def joinLoss (I : P → L → Prop) (d : Axis) (b : Bool) := univ.filter fun q : Corner → P ↦
  (q (first d b),q (step d (first d b))) ∉ covered I

theorem join_cost (d : Axis) (b : Bool) : (joinLoss I d b).card ≤ (covered I)ᶜ.card * (Fintype.card P)^2 := by
  let s := joinLoss I d b
  let pair (x : ↥s) (v : Bool) := (x.val (first d v),x.val (step d (first d v)))
  refine (charge s (covered I)ᶜ (fun x ↦ pair x b) (fun x ↦ mem_compl.mpr (mem_filter.mp x.property).2) (fun x ↦ pair x (!b)) ?_).trans_eq (by simp [sq])
  intro x y h g; funext z; rcases opp_cases d b z with rfl|rfl|rfl|rfl
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h
  · exact congrArg Prod.fst g
  · exact congrArg Prod.snd g

def flatLoss (I : P → L → Prop) (z : Corner) := univ.filter fun q : Corner → P ↦ ∃ l, ∀ t, t ≠ z → I (q t) l

theorem flat_cost {D : ℕ} (hl : ∀ l, degree (dual I) l ≤ D) (z : Corner) :
    (flatLoss I z).card ≤ Fintype.card L * (Fintype.card P * D^3) := by
  let s := flatLoss I z
  choose l hon using fun x : ↥s ↦ (mem_filter.mp x.property).2
  let aux (x : ↥s) : P × (Axis → Fin D) := (x.val z,fun d ↦ number hl (hon x _ (step_ne d z)))
  refine (charge s univ l (fun _ ↦ mem_univ _) aux ?_).trans_eq (by simp)
  intro x y he hh; funext t; rcases steps z t with rfl|⟨d,rfl⟩
  · exact congrArg Prod.fst hh
  · exact number_inj (hl := hl) (hp := hon x _ (step_ne d z)) (hq := hon y _ (step_ne d z)) he (congrArg (fun a : P × (Axis → Fin D) ↦ a.2 d) hh)

def oppLoss (I : P → L → Prop) (d : Axis) := univ.filter fun q : Corner → P ↦
  ∃ lm : L × L, lm ∉ covered (dual I) ∧ ∀ z, I (q z) (if slot d z then lm.2 else lm.1)

theorem opp_cost {D : ℕ} (hl : ∀ l, degree (dual I) l ≤ D) (d : Axis) :
    (oppLoss I d).card ≤ (covered (dual I))ᶜ.card * D^4 := by
  let s := oppLoss I d
  choose lm hm hon using fun x : ↥s ↦ (mem_filter.mp x.property).2
  refine (charge s (covered (dual I))ᶜ lm (fun x ↦ mem_compl.mpr (hm x)) (fun x z ↦ number hl (hon x z)) ?_).trans_eq (by simp)
  intro x y he hh; funext z; exact number_inj (by rw [he]) (congr_fun hh z)

def unopened (I : P → L → Prop) := univ.filter fun q : Corner → P ↦ ¬Nonempty (Open I q)

private theorem build_open {q : Corner → P} (hj : ∀ d b, q ∉ joinLoss I d b)
    (hf : ∀ z, q ∉ flatLoss I z) (ho : ∀ d, q ∉ oppLoss I d) : Nonempty (Open I q) := by
  have joined d b : ∃ l, I (q (first d b)) l ∧ I (q (step d (first d b))) l :=
    (mem_covered.mp (not_not.mp fun he ↦ hj d b (mem_filter.mpr ⟨mem_univ _,he⟩))).2
  choose side h₁ h₂ using joined
  have hOn z d : I (q z) (side d (slot d z)) := by
    generalize he : slot d z = b; rcases end_cases d b z he with rfl|rfl
    · exact h₁ _ _
    · exact h₂ _ _
  have meet d : ∃ p, I p (side d false) ∧ I p (side d true) := by
    have hh : (side d false,side d true) ∈ covered (dual I) := by
      by_contra hn; apply ho d (mem_filter.mpr ⟨mem_univ _,_,hn,?_⟩)
      intro z; specialize hOn z d; cases he : slot d z <;> simpa [he] using hOn
    exact (mem_covered.mp hh).2
  choose a ha hb using meet
  exact ⟨⟨side,a,hOn,fun d b ↦ by cases b; exact ha d; exact hb d,
    fun z l hh ↦ hf z (mem_filter.mpr ⟨mem_univ _,l,hh⟩)⟩⟩

theorem union_cost {X A : Type*} [Fintype A] [DecidableEq X] (s : A → Finset X) {n : ℕ} (hs : ∀ a, (s a).card ≤ n) :
    (univ.biUnion s).card ≤ Fintype.card A*n := card_biUnion_le.trans ((sum_le_sum (fun a _ ↦ hs a)).trans_eq (by simp))

theorem unopened_cost {D : ℕ} (hl : ∀ l, degree (dual I) l ≤ D) :
    (unopened I).card ≤ 6*((covered I)ᶜ.card*(Fintype.card P)^2) +
      4*(Fintype.card L*(Fintype.card P*D^3)) + 3*((covered (dual I))ᶜ.card*D^4) := by
  classical
  let J (t : Axis × Bool) := joinLoss I t.1 t.2
  have sub : unopened I ⊆ (univ.biUnion J ∪ univ.biUnion (flatLoss I)) ∪ univ.biUnion (oppLoss I) := by
    intro q hq; by_contra hn
    have hn' := not_or.mp (fun h ↦ hn (mem_union.mpr h))
    have hnj := not_or.mp (fun h ↦ hn'.1 (mem_union.mpr h))
    exact (mem_filter.mp hq).2 (build_open (fun d b he ↦ hnj.1 (mem_biUnion.mpr ⟨(d,b),mem_univ _,he⟩))
      (fun z he ↦ hnj.2 (mem_biUnion.mpr ⟨z,mem_univ _,he⟩)) (fun d he ↦ hn'.2 (mem_biUnion.mpr ⟨d,mem_univ _,he⟩)))
  have hj := union_cost J (fun t ↦ join_cost (I := I) t.1 t.2); have hf := union_cost _ (flat_cost hl); have ho := union_cost _ (opp_cost hl)
  simp only [Fintype.card_prod,card_axis,Fintype.card_bool] at hj hf ho
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans (Nat.add_le_add hj hf)) ho))

end Quartet
end
end Shadow713.Trace.Cluster
