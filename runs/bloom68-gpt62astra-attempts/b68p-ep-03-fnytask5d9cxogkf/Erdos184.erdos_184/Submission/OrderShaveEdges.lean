import Submission.Targets

/-! Finite edge bookkeeping for cuts, incident edges, and heavy vertices. -/
namespace EG.OrderTools
open Finset
variable {V : Type*} [DecidableEq V]

@[simp] theorem mem_nbr [Fintype V] {E : Ed V} {v w : V} : w ∈ nbr E v ↔ s(v,w) ∈ E := by simp [nbr]

def inside (E : Ed V) (S : Finset V) : Ed V := E.filter (fun e => e.toFinset ⊆ S)

def touching (E : Ed V) (U : Finset V) : Ed V := E.filter (fun e => ¬ Disjoint e.toFinset U)

@[simp] theorem mem_inside {E : Ed V} {S : Finset V} {v w : V} :
    s(v,w) ∈ inside E S ↔ s(v,w) ∈ E ∧ v ∈ S ∧ w ∈ S := by
  simp [inside,Sym2.toFinset_mk_eq,Finset.insert_subset_iff]

@[simp] theorem mem_touching {E : Ed V} {U : Finset V} {v w : V} :
    s(v,w) ∈ touching E U ↔ s(v,w) ∈ E ∧ (v ∈ U ∨ w ∈ U) := by
  simp [touching,Sym2.toFinset_mk_eq]; tauto

theorem inside_on (E : Ed V) (S : Finset V) : On (inside E S) S := by
  intro a b h; exact (mem_inside.mp h).2

theorem touching_bound {E : Ed V} {S U : Finset V} (hon : On E S) :
    (touching E U).card ≤ U.card * S.card := by
  let f : V × V → Sym2 V := fun (a,b) => s(a,b)
  have hsub : touching E U ⊆ (U ×ˢ S).image f := by
    intro e he
    induction e using Sym2.ind with | h a b =>
      obtain ⟨he,ha | hb⟩ := mem_touching.mp he
      · exact mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,(hon _ _ he).2⟩,rfl⟩
      · exact mem_image.mpr ⟨(b,a),Finset.mem_product.mpr ⟨hb,(hon _ _ he).1⟩,Sym2.eq_swap⟩
  exact (card_le_card hsub).trans (card_image_le.trans_eq (by simp))

theorem order_bound {E : Ed V} {S : Finset V} (hon : On E S) : E.card ≤ S.card * S.card := by
  have he : touching E S = E := by
    apply Finset.Subset.antisymm (filter_subset ..); intro e h
    induction e using Sym2.ind with | h a b => exact mem_touching.mpr ⟨h,.inl (hon a b h).1⟩
  simpa [he] using (touching_bound (U := S) hon)

variable [Fintype V]

def cross (E : Ed V) (X Y : Finset V) := ∑ v ∈ Y, (nbr E v ∩ X).card

/-- Unlike edge counts on arbitrary overlapping sets, `cross` counts oriented pairs. -/
theorem cut_bound {E : Ed V} {S X : Finset V} (hon : On E S) :
    (E \ (inside E X ∪ inside E (S \ X))).card ≤ cross E X (S \ X) := by
  classical
  let f := fun v : V => (nbr E v ∩ X).image (fun w => s(v,w))
  have hsub : E \ (inside E X ∪ inside E (S \ X)) ⊆ (S \ X).biUnion f := by
    intro e he
    induction e using Sym2.ind with | h a b =>
      obtain ⟨he,hn⟩ := Finset.mem_sdiff.mp he
      obtain ⟨ha,hb⟩ := hon a b he
      simp only [mem_union,mem_inside,mem_sdiff,ha,hb,he,true_and,not_or] at hn
      by_cases hax : a ∈ X
      · have hbx : b ∉ X := fun h => hn.1 ⟨hax,h⟩
        exact mem_biUnion.mpr ⟨b,mem_sdiff.mpr ⟨hb,hbx⟩,mem_image.mpr
          ⟨a,mem_inter.mpr ⟨mem_nbr.mpr (Sym2.eq_swap ▸ he),hax⟩,Sym2.eq_swap⟩⟩
      · have hbx : b ∈ X := by by_contra h; exact hn.2 ⟨hax,h⟩
        exact mem_biUnion.mpr ⟨a,mem_sdiff.mpr ⟨ha,hax⟩,mem_image.mpr
          ⟨b,mem_inter.mpr ⟨mem_nbr.mpr he,hbx⟩,rfl⟩⟩
  exact (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum (fun _ _ => card_image_le)))

/-- Bad vertices are few even when the used edge set has highly irregular degrees. -/
theorem degree_sum_le (D : Ed V) (S : Finset V) : (∑ v ∈ S, (nbr D v).card) ≤ 2*D.card := by
  classical
  have hle (v : V) : (nbr D v).card ≤ (D.filter (fun e => v ∈ e)).card := by
    apply Finset.card_le_card_of_injOn (fun w => s(v,w))
    · intro w hw; exact mem_filter.mpr ⟨mem_nbr.mp hw,Sym2.mem_mk_left ..⟩
    · intro a _ b _ hab; exact Sym2.congr_right.mp hab
  calc
    _ ≤ ∑ v ∈ S, (D.filter (fun e => v ∈ e)).card := sum_le_sum (fun v _ => hle v)
    _ = ∑ e ∈ D, (S.filter (fun v => v ∈ e)).card := by simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    _ ≤ ∑ _e ∈ D, 2 := by
      apply sum_le_sum; intro e he
      have h : S.filter (fun v => v ∈ e) ⊆ e.toFinset := fun v hv => Sym2.mem_toFinset.mpr (mem_filter.mp hv).2
      refine (card_le_card h).trans ?_
      rw [Sym2.card_toFinset]; split <;> decide
    _ = _ := by simp [Nat.mul_comm]

def heavy (D : Ed V) (S : Finset V) (d : ℕ) := S.filter (fun v => d < (nbr D v).card)

theorem heavy_bound (D : Ed V) (S : Finset V) (d : ℕ) : d * (heavy D S d).card ≤ 2*D.card := by
  calc
    _ = ∑ _v ∈ heavy D S d, d := by simp [Nat.mul_comm]
    _ ≤ ∑ v ∈ heavy D S d, (nbr D v).card := sum_le_sum (fun _ hv => (mem_filter.mp hv).2.le)
    _ ≤ 2*D.card := degree_sum_le ..

end EG.OrderTools
