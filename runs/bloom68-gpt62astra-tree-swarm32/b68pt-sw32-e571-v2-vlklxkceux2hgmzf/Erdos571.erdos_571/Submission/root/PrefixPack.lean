import Submission.Admission

/-! Greedy packing of admissible connecting paths, with a fixed forbidden vertex set. -/

namespace Erdos571.Seq

open Finset
variable {V J : Type*} {j : ℕ}

/-- The internal vertex images, i.e., slots strictly between the two ends. -/
noncomputable def innerVertices (p : Word V j) : Finset V := by
  classical exact (univ.filter fun r : Fin j ↦ 0 < r.val).image fun r ↦ p r.castSucc

@[simp] theorem mem_innerVertices {z : V} {p : Word V j} :
    z ∈ innerVertices p ↔ ∃ r : Fin (j+1), 0 < r.val ∧ r.val < j ∧ p r = z := by
  classical
  constructor
  · intro h
    obtain ⟨r,hr,eq⟩ := mem_image.mp h
    exact ⟨r.castSucc,(mem_filter.mp hr).2,r.isLt,eq⟩
  · rintro ⟨r,lo,hi,eq⟩
    exact mem_image.mpr ⟨⟨r.val,hi⟩,mem_filter.mpr ⟨mem_univ _,lo⟩,eq⟩

theorem card_innerVertices_le (p : Word V j) : (innerVertices p).card ≤ j := by
  classical exact card_image_le.trans ((card_filter_le _ _).trans (by simp))

variable [Fintype V]

/-- For any internal position and any specified host vertex, at most D²
of the candidate paths from x to y visit that vertex at that position. -/
theorem adm_atPos_card_le (G : SimpleGraph V) (bound : ℕ → ℕ)
    {j D : ℕ} (hD : ∀ q < j, bound q ≤ D) (x y z : V) (r : Fin (j+1))
    (lo : 0 < r.val) (hi : r.val < j) :
    (atPos (fibers (adm G bound j) x y) r z).card ≤ D^2 := by
  apply le_trans (interior_bound (G := G) (bound := bound) lo hi ?_ ?_)
  · simpa [pow_two] using Nat.mul_le_mul (hD _ hi) (hD (j-r.val) (by omega))
  · intro p hp; exact sub_mem_light_of_adm hp _ _ _ hi
  · intro p hp; exact sub_mem_light_of_adm hp _ _ _ (by omega)

/-- A sufficiently large admissible fiber contains a path avoiding W internally. -/
theorem exists_fiber_disjoint_inner (G : SimpleGraph V) (bound : ℕ → ℕ) {j D : ℕ}
    (hD : ∀ q < j, bound q ≤ D) (x y : V) (W : Finset V)
    (hf : W.card * j * D^2 < (fibers (adm G bound j) x y).card) :
    ∃ p ∈ fibers (adm G bound j) x y, Disjoint (innerVertices p) W := by
  classical
  let A := fibers (adm G bound j) x y
  let bad (z : V) := (univ.filter fun i : Fin j ↦ 0 < i.val).biUnion fun i ↦ atPos A i.castSucc z
  have hcount (z : V) : (bad z).card ≤ j*D^2 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _i ∈ univ.filter (fun i : Fin j ↦ 0 < i.val), D^2 :=
        sum_le_sum fun i hi ↦ adm_atPos_card_le G bound hD x y z i.castSucc (mem_filter.mp hi).2 i.isLt
      _ ≤ j*D^2 := by
        simp only [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ <| by simpa using card_filter_le univ (fun i : Fin j ↦ 0 < i.val)
  by_contra! h
  have sub : A ⊆ W.biUnion bad := by
    intro p hp
    obtain ⟨z,hz,hw⟩ := not_disjoint_iff.mp (h p hp)
    obtain ⟨r,lo,hi,hr⟩ := mem_innerVertices.mp hz
    let i : Fin j := ⟨r.val,hi⟩
    exact mem_biUnion.mpr ⟨z,hw,mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,lo⟩,
      mem_atPos.mpr ⟨hp,hr⟩⟩⟩
  have hcard := (card_le_card sub).trans (card_biUnion_le.trans (sum_le_sum (fun z _ ↦ hcount z)))
  exact (not_le.mpr hf) (by simpa [A,Nat.mul_assoc] using hcard)

/-- Simultaneously route arbitrarily prescribed (possibly repeated) endpoint
pairs, with mutually disjoint interiors avoiding W. -/
theorem pack_prefixes (G : SimpleGraph V) (bound : ℕ → ℕ) [Fintype J]
    (x y : J → V) (W : Finset V) {j D : ℕ} (hD : ∀ q < j, bound q ≤ D)
    (ht : (W.card + j * Fintype.card J)*j*D^2 ≤ bound j)
    (hf : ∀ i, bound j < (fibers (adm G bound j) (x i) (y i)).card) :
    ∃ P : J → Word V j, (∀ i, Valid G (P i) ∧ fst (P i) = x i ∧
      lst (P i) = y i ∧ Disjoint (innerVertices (P i)) W) ∧
      ∀ i i', i ≠ i' → Disjoint (innerVertices (P i)) (innerVertices (P i')) := by
  classical
  let Good (I : Finset J) := ∃ P : J → Word V j,
    (∀ i ∈ I, P i ∈ fibers (adm G bound j) (x i) (y i) ∧ Disjoint (innerVertices (P i)) W) ∧
    ∀ i ∈ I, ∀ i' ∈ I, i ≠ i' → Disjoint (innerVertices (P i)) (innerVertices (P i'))
  have good : ∀ I, Good I := by
    intro I
    induction I using Finset.induction_on with
    | empty => exact ⟨fun i _ ↦ x i,by simp,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨P,hP,hd⟩ := ih
      let Z := W ∪ S.biUnion fun i' ↦ innerVertices (P i')
      have hsc : (S.biUnion fun i' ↦ innerVertices (P i')).card ≤ j * Fintype.card J := by
        apply card_biUnion_le.trans
        apply (sum_le_sum (fun i' (_ : i' ∈ S) ↦ card_innerVertices_le (P i'))).trans
        simpa [Nat.mul_comm] using Nat.mul_le_mul_right j S.card_le_univ
      have hZ : Z.card ≤ W.card + j * Fintype.card J :=
        (card_union_le _ _).trans (Nat.add_le_add_left hsc _)
      obtain ⟨p,hp,hpZ⟩ := exists_fiber_disjoint_inner G bound hD (x i) (y i) Z <|
        lt_of_le_of_lt ((Nat.mul_le_mul_right (D^2) (Nat.mul_le_mul_right j hZ)).trans ht) (hf i)
      have hpW : Disjoint (innerVertices p) W := hpZ.mono_right subset_union_left
      have hpS (b : J) (hb : b ∈ S) : Disjoint (innerVertices p) (innerVertices (P b)) :=
        hpZ.mono_right fun v hv ↦ mem_union_right _ (mem_biUnion.mpr ⟨b,hb,hv⟩)
      let P' := Function.update P i p
      refine ⟨P',?_,?_⟩
      · intro a ha
        by_cases e : a = i
        · subst a; simpa [P'] using And.intro hp hpW
        · simpa [P',e] using hP a ((mem_insert.mp ha).resolve_left e)
      · intro a ha b hb hne
        by_cases ea : a = i
        · subst a
          have hbne : b ≠ i := Ne.symm hne
          simpa [P',hbne] using hpS b ((mem_insert.mp hb).resolve_left hbne)
        by_cases eb : b = i
        · subst b
          simpa [P',ea] using (hpS a ((mem_insert.mp ha).resolve_left ea)).symm
        simpa [P',ea,eb] using hd a ((mem_insert.mp ha).resolve_left ea) b ((mem_insert.mp hb).resolve_left eb) hne
  obtain ⟨P,hP,hd⟩ := good univ
  refine ⟨P,?_,fun i i' hne ↦ hd i (mem_univ _) i' (mem_univ _) hne⟩
  intro i
  obtain ⟨hpi,hW⟩ := hP i (mem_univ _)
  obtain ⟨ha,hf,hl⟩ := mem_fibers.mp hpi
  exact ⟨(mem_adm.mp ha).1,hf,hl,hW⟩

end Erdos571.Seq
