import Submission.ShadowPencilChart

/-! # The price of nonunique joins and meets in two sorts

Count **ordered quartets**, not presentations. Fix just one incident diagram
for each presented quartet. In a bad join charge remember the two points and
the indicated line; in a bad meet charge remember the two lines and their
indicated point. The other labels in each code have bounded branching. No
linearity, typical-frame, or bounded multiplicity of a diagram is assumed.
-/

namespace Shadow713.Pencil

open Finset
open scoped Classical
noncomputable section

variable {P L : Type*} [Fintype P] [Fintype L] {I : P → L → Prop}

abbrev atSide (x : Presented I) (z : Corner) (d : Axis) : L := (witness x).side d (slot d z)

omit [Fintype P] [Fintype L] in
theorem along_on (x : Presented I) (z : Corner) (d : Axis) : I (x.val (step d z)) (atSide x z d) := by
  simpa only [atSide, slot_step] using (witness x).cornerOn (step d z) d

/-- All the uniqueness needed to use the four corners as board entries. -/
def Sound (x : Presented I) : Prop :=
  (∀ z d, codeg I (x.val z) ((witness x).anchor d) = 1) ∧
  ∀ z d e, d ≠ e → codeg (dual I) (atSide x z d) (atSide x z e) = 1

abbrev CleanQ (I : P → L → Prop) := {x : Presented I // Sound x}

def joinLoss (I : P → L → Prop) (z : Corner) (d : Axis) : Finset (Presented I) :=
  univ.filter fun x ↦ codeg I (x.val z) ((witness x).anchor d) ≠ 1

def meetLoss (I : P → L → Prop) (z : Corner) (d e : Axis) : Finset (Presented I) :=
  univ.filter fun x ↦ d ≠ e ∧ codeg (dual I) (atSide x z d) (atSide x z e) ≠ 1

private abbrev JoinCode (I : P → L → Prop) :=
  (b : Flag I) × (↥(neigh (dual I) b.2.2.val) ×
    ((m : ↥(neigh I b.2.1)) × (↥(neigh (dual I) m.val) × ↥(neigh (dual I) m.val))))

private def joinCode (z : Corner) (d : Axis) (x : ↥(joinLoss I z d)) : JoinCode I :=
  let w := witness x.val
  let t := step (other d) z
  ⟨flag (mem_filter.mp x.property).2 (w.cornerOn z d) (w.anchorOn d _),
   ⟨_, mem_neigh.mpr (along_on x.val z d)⟩,
   ⟨_, mem_neigh.mpr (w.anchorOn d (slot d t))⟩,
   ⟨_, mem_neigh.mpr (w.cornerOn t d)⟩, ⟨_, mem_neigh.mpr (along_on x.val t d)⟩⟩

private theorem joinCode_inj (z : Corner) (d : Axis) : Function.Injective (joinCode (I := I) z d) := by
  intro x y h
  apply Subtype.ext; apply Subtype.ext; funext t
  rcases cover_corners d (other d) (ne_other d) z t with rfl | rfl | rfl | rfl
  · exact congrArg (fun c : JoinCode I ↦ c.1.1) h
  · exact congrArg (fun c : JoinCode I ↦ c.2.1.val) h
  · exact congrArg (fun c : JoinCode I ↦ c.2.2.2.1.val) h
  · exact congrArg (fun c : JoinCode I ↦ c.2.2.2.2.val) h

/-- Per corner and axis: the actual join multiplicity times four degree choices. -/
theorem card_joinLoss_le (z : Corner) (d : Axis) {D : ℕ}
    (hp : ∀ p, degree I p ≤ D) (hl : ∀ l, degree (dual I) l ≤ D) :
    (joinLoss I z d).card ≤ Fintype.card (Flag I) * D^4 := by
  have inner (p : P) : (∑ m : ↥(neigh I p), degree (dual I) m.val * degree (dual I) m.val) ≤ D*(D*D) := by
    calc
      _ ≤ ∑ _m : ↥(neigh I p), D * D := sum_le_sum fun m _ ↦ Nat.mul_le_mul (hl m) (hl m)
      _ ≤ _ := by simpa only [sum_const, card_univ, Fintype.card_coe, Nat.nsmul_eq_mul, degree] using
                    Nat.mul_le_mul_right (D*D) (hp p)
  calc
    (joinLoss I z d).card = Fintype.card ↥(joinLoss I z d) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (JoinCode I) := Fintype.card_le_of_injective _ (joinCode_inj z d)
    _ = ∑ b : Flag I, degree (dual I) b.2.2.val *
        ∑ m : ↥(neigh I b.2.1), degree (dual I) m.val * degree (dual I) m.val := by
      simp only [JoinCode, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe, degree]
    _ ≤ ∑ _b : Flag I, D * (D*(D*D)) := sum_le_sum fun b _ ↦ Nat.mul_le_mul (hl _) (inner _)
    _ = _ := by simp only [sum_const, card_univ, Nat.nsmul_eq_mul]; ring

private abbrev MeetCode (I : P → L → Prop) :=
  (b : Flag (dual I)) × (↥(neigh (dual I) b.1) × ↥(neigh (dual I) b.2.1) × P)

private def meetCode (z : Corner) (d e : Axis) (x : ↥(meetLoss I z d e)) : MeetCode I :=
  ⟨flag (mem_filter.mp x.property).2.2 ((witness x.val).cornerOn z d) ((witness x.val).cornerOn z e),
   ⟨_, mem_neigh.mpr (along_on x.val z d)⟩, ⟨_, mem_neigh.mpr (along_on x.val z e)⟩,
   x.val.val (step d (step e z))⟩

omit [Fintype L] in
private theorem meetCode_inj (z : Corner) (d e : Axis) : Function.Injective (meetCode (I := I) z d e) := by
  intro x y h
  have hde := (mem_filter.mp x.property).2.1
  apply Subtype.ext; apply Subtype.ext; funext t
  rcases cover_corners d e hde z t with rfl | rfl | rfl | rfl
  · exact congrArg (fun c : MeetCode I ↦ c.1.2.2.val) h
  · exact congrArg (fun c : MeetCode I ↦ c.2.1.val) h
  · exact congrArg (fun c : MeetCode I ↦ c.2.2.1.val) h
  · exact congrArg (fun c : MeetCode I ↦ c.2.2.2) h

/-- Per corner and ordered axis pair: a witnessed bad meet, two bounded
choices on its lines, and a free fourth point. -/
theorem card_meetLoss_le (z : Corner) (d e : Axis) {D : ℕ} (hl : ∀ l, degree (dual I) l ≤ D) :
    (meetLoss I z d e).card ≤ Fintype.card (Flag (dual I)) * (D^2 * Fintype.card P) := by
  calc
    (meetLoss I z d e).card = Fintype.card ↥(meetLoss I z d e) := (Fintype.card_coe _).symm
    _ ≤ Fintype.card (MeetCode I) := Fintype.card_le_of_injective _ (meetCode_inj z d e)
    _ = ∑ b : Flag (dual I), degree (dual I) b.1 * (degree (dual I) b.2.1 * Fintype.card P) := by
      simp only [MeetCode, Fintype.card_sigma, Fintype.card_prod, Fintype.card_coe, degree]
    _ ≤ ∑ _b : Flag (dual I), D * (D * Fintype.card P) := by
      exact sum_le_sum fun b _ ↦ Nat.mul_le_mul (hl _) (Nat.mul_le_mul_right _ (hl _))
    _ = _ := by simp only [sum_const, card_univ, Nat.nsmul_eq_mul]; ring

/-- Finite discard budget. The terms `|P| D` and `|L| D` let the caller omit
*all* diagonal pairs from both input masses, even in a degenerate chart. -/
def discard (I : P → L → Prop) (D : ℕ) :=
  12 * ((badMass I + Fintype.card P * D) * D^4) +
    36 * ((badMass (dual I) + Fintype.card L * D) * (D^2 * Fintype.card P))

theorem clean_count {D : ℕ} (hp : ∀ p, degree I p ≤ D) (hl : ∀ l, degree (dual I) l ≤ D) :
    Fintype.card P ^ 4 ≤ Fintype.card (CleanQ I) + failures I + discard I D := by
  let J : Corner × Axis → Finset (Presented I) := fun t ↦ joinLoss I t.1 t.2
  let M : Corner × Axis × Axis → Finset (Presented I) := fun t ↦ meetLoss I t.1 t.2.1 t.2.2
  have sub : (univ.filter fun x : Presented I ↦ ¬ Sound x) ⊆ univ.biUnion J ∪ univ.biUnion M := by
    intro x hx; have hn := (mem_filter.mp hx).2
    by_cases hj : ∀ z d, codeg I (x.val z) ((witness x).anchor d) = 1
    · have hm : ¬ ∀ z d e, d ≠ e → codeg (dual I) (atSide x z d) (atSide x z e) = 1 := fun h ↦ hn ⟨hj, h⟩
      push Not at hm
      obtain ⟨z,d,e,hde,he⟩ := hm
      exact mem_union_right _ (mem_biUnion.mpr ⟨(z,d,e), mem_univ _, mem_filter.mpr ⟨mem_univ _, hde, he⟩⟩)
    · push Not at hj
      obtain ⟨z,d,hd⟩ := hj
      exact mem_union_left _ (mem_biUnion.mpr ⟨(z,d), mem_univ _, mem_filter.mpr ⟨mem_univ _, hd⟩⟩)
  have j : (univ.biUnion J).card ≤ 12 * ((badMass I + Fintype.card P * D) * D^4) := by
    refine card_biUnion_le.trans ((sum_le_sum (fun t _ ↦
      (card_joinLoss_le t.1 t.2 hp hl).trans (Nat.mul_le_mul_right _ (card_flag_le I hp)))).trans_eq ?_)
    simp [Fintype.card_prod]
  have m : (univ.biUnion M).card ≤ 36 * ((badMass (dual I) + Fintype.card L * D) * (D^2 * Fintype.card P)) := by
    refine card_biUnion_le.trans ((sum_le_sum (fun t _ ↦
      (card_meetLoss_le t.1 t.2.1 t.2.2 hl).trans (Nat.mul_le_mul_right _ (card_flag_le (dual I) hl)))).trans_eq ?_)
    simp [Fintype.card_prod]
  have hn := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add j m))
  have split : Fintype.card (CleanQ I) + (univ.filter fun x : Presented I ↦ ¬ Sound x).card =
      Fintype.card (Presented I) := by simp [CleanQ, Fintype.card_subtype, card_filter_add_card_filter_not]
  have total := presented_add_failures I
  unfold discard; omega

end
end Shadow713.Pencil
