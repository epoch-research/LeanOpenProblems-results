import Submission.E713.MixedLinkFibers

/-! # Mixed path count from pairs of turns -/
namespace E713.MixedLink
open Finset
open scoped Classical BigOperators
noncomputable section
variable {X Y : Type*} [Fintype X] [Fintype Y] {d : Data X Y} {K L b : ℕ}

private theorem ext_choices {A B U V : Pair X} {h y t : Y} :
    Ext d ⟨A,V,h,U⟩ y t B ↔
    A ∈ d.turn h y ∧ t ∈ (univ.erase h) ∧ B ∈ off (d.turn t y) (feet A) ∧
    U ∈ off (d.F h) (feet A ∪ feet B) ∧ V ∈ off (d.F t) (feet A ∪ feet B ∪ feet U) := by
  rw [off_one,off_two,off_three,mem_erase]; simp only [mem_univ,and_true]
  constructor
  · intro e
    exact ⟨e.turnA,e.ne.symm,⟨e.turnB,e.ba⟩,⟨e.good.uF,e.good.au.symm,e.bu.symm⟩,
      e.vF,e.good.av.symm,e.bv.symm,e.good.uv.symm⟩
  · rintro ⟨ha,hne,⟨hb,hba⟩,⟨hu,hua,hub⟩,hv,hva,hvb,hvu⟩
    exact ⟨⟨((mem_turn _).mp ha).1.1,((mem_turn _).mp ha).2.1,hu,((mem_F _).mp hv).1,
      hua.symm,hva.symm,hvu.symm⟩,ha,hb,hv,hne.symm,hba,hub.symm,hvb.symm⟩

/-- Given the first turn `(h,A,y)` and a distinct second spoke `t`, choose the
new pair, then the first hub, then the opposite hub. -/
def Data.completions (d : Data X Y) (h : Y) (A : Pair X) (y t : Y) : ℕ :=
  ∑ B ∈ off (d.turn t y) (feet A), ∑ U ∈ off (d.F h) (feet A ∪ feet B),
    (off (d.F t) (feet A ∪ feet B ∪ feet U)).card

private def regroup : (Y × Y × Pair X × Y × Pair X × Pair X × Pair X) ≃
    (Site X Y × Y × Y × Pair X) where
  toFun := fun ⟨y,h,A,t,B,U,V⟩ ↦ (⟨A,V,h,U⟩,y,t,B)
  invFun := fun ⟨p,y,t,B⟩ ↦ (y,p.h,p.a,t,B,p.u,p.v)
  left_inv := fun _ ↦ rfl
  right_inv := fun _ ↦ rfl

private theorem sum_seven {A B C D E F G : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype E] [Fintype F] [Fintype G]
    (f : A × B × C × D × E × F × G → ℕ) :
    ∑ z, f z = ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ f', ∑ g, f (a,b,c,d,e,f',g) := by
  simp only [Fintype.sum_prod_type]

theorem E_choices (d : Data X Y) :
    d.E = ∑ y, ∑ h, ∑ A ∈ d.turn h y, ∑ t ∈ univ.erase h, d.completions h A y t := by
  let val : Site X Y × Y × Y × Pair X → ℕ := fun ⟨p,y,t,B⟩ ↦ if Ext d p y t B then 1 else 0
  calc
    _ = ∑ z, val z := by simp only [Fintype.sum_prod_type,Data.E,Data.deg,Data.cell,card_filter,val]
    _ = ∑ z, val (regroup z) := (regroup.sum_comp val).symm
    _ = _ := by
      rw [sum_seven]
      change (∑ y, ∑ h, ∑ A, ∑ t, ∑ B, ∑ U, ∑ V,
        if Ext d ⟨A,V,h,U⟩ y t B then 1 else 0) = _
      simp only [ext_choices,ite_and,sum_ite_irrel,sum_const_zero,sum_ite_mem_eq,
        Data.completions,sum_const,Nat.smul_one_eq_cast,Nat.cast_id]

private theorem grow {α : Type*} (s : Finset α) (f : α → ℕ) {m z k : ℕ}
    (hm : m ≤ 2*s.card) (hf : ∀ i ∈ s, z ≤ k * f i) :
    m*z ≤ (2*k) * ∑ i ∈ s, f i := by
  calc
    _ ≤ (2*s.card)*z := Nat.mul_le_mul_right _ hm
    _ = 2 * ∑ _i ∈ s, z := by simp [mul_assoc]
    _ ≤ 2 * ∑ i ∈ s, k*f i := Nat.mul_le_mul_left _ (sum_le_sum hf)
    _ = _ := by rw [← mul_sum, mul_assoc]

private theorem enough (bd : Bounds d K L b) {h y : Y} {A : Pair X} (ha : A ∈ d.turn h y) (t : Y) :
    (d.turn t y).card * (b*b) ≤ 8 * d.completions h A y t := by
  apply grow (k := 4)
  · exact off_turn _ _ _ _ ((feet_le A).trans (by decide))
  intro B hB
  apply grow (k := 2)
  · exact off_hub bd ((mem_turn _).mp ha).1.1 _ ((feet2_le A B).trans (by decide))
  intro U _
  exact off_hub bd ((mem_turn _).mp (off_one.mp hB).1).1.1 _ (feet3_le A B U)

def Data.ending (d : Data X Y) (y : Y) : ℕ := ∑ h, (d.turn h y).card

private theorem first_turn_bound (bd : Bounds d K L b) {h y : Y} {A : Pair X} (ha : A ∈ d.turn h y) :
    b^2 * d.ending y ≤ b^2 * L^2 + 8 * ∑ t ∈ univ.erase h, d.completions h A y t := by
  unfold Data.ending
  rw [← add_sum_erase univ (fun t ↦ (d.turn t y).card) (mem_univ h), Nat.mul_add]
  apply Nat.add_le_add (Nat.mul_le_mul_left _ (turn_cap bd _ _))
  rw [mul_sum,mul_sum]
  exact sum_le_sum fun t _ ↦ by simpa only [sq,mul_comm (b*b)] using enough bd ha t

private theorem ending_sum (d : Data X Y) (f : Y → ℕ) :
    (∑ y, ∑ h, ∑ _A ∈ d.turn h y, f y) = ∑ y, d.ending y * f y := by
  simp [Data.ending,sum_mul]

/-- The lower half of (2), without division or truncated subtraction. -/
theorem lower_bound (bd : Bounds d K L b) :
    b^2 * d.S^2 ≤ Fintype.card Y * (b^2 * L^2 * d.S + 8*d.E) := by
  have cs : d.S^2 ≤ Fintype.card Y * ∑ y, d.ending y ^ 2 := by
    simpa [Data.S,Data.ending] using sum_mul_sq_le_sq_mul_sq univ (fun _ : Y ↦ (1:ℕ)) d.ending
  have mixed := sum_le_sum (s := (univ : Finset Y)) fun y _ ↦
    sum_le_sum (s := (univ : Finset Y)) fun h _ ↦
      sum_le_sum (s := d.turn h y) fun A hA ↦ first_turn_bound bd hA
  rw [ending_sum] at mixed
  have lhs : (∑ y, d.ending y * (b^2 * d.ending y)) = b^2 * ∑ y, d.ending y ^ 2 := by
    rw [mul_sum]; apply sum_congr rfl; intros; ring
  rw [lhs] at mixed
  simp only [sum_add_distrib, ← mul_sum] at mixed
  rw [← E_choices] at mixed
  have same : (∑ y, ∑ h, ∑ _A ∈ d.turn h y, b^2 * L^2) = b^2 * L^2 * d.S := by
    simp [Data.S,sum_const,← sum_mul,mul_comm (b^2*L^2)]
  simp only [← mul_sum] at same
  rw [same] at mixed
  calc b^2 * d.S^2 ≤ b^2 * (Fintype.card Y * ∑ y, d.ending y ^ 2) := Nat.mul_le_mul_left _ cs
       _ = Fintype.card Y * (b^2 * ∑ y, d.ending y ^ 2) := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ mixed

end
end E713.MixedLink
