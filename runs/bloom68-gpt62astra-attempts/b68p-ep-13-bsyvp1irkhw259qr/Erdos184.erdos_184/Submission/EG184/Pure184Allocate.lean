import Submission.EG184.Pure184Pattern

/-! Charge link starts and finishes to distinct ordinary incidences, then allocate
all gaps, across the entire batch, in the one bank. -/
open SimpleGraph
open scoped Classical
namespace EG184Work.Pure184
open Tolerant184 LinkSupply184
variable {V J : Type*} [Fintype V] [Fintype J] {g : ℕ}

abbrev Idx (P : J → Pattern V) := Σ j, (P j).gaps

noncomputable def target (P : J → Pattern V) (H : Finset V) (j : J) : Finset V :=
  H ∪ Finset.univ.image (P j).T.port

noncomputable def req (P : J → Pattern V) (f : V → Fin g) (z : Idx P) : Request V J :=
  let T := (P z.1).T
  let x := T.port z.2.val
  ⟨x,T.port (z.2.val+1),Finset.univ.filter (f · = f x),z.1⟩

private theorem load_at (F : SimpleGraph V) (P : J → Pattern V) (E : J → Finset (Sym2 V))
    (sep : Pairwise fun i j ↦ Disjoint (E i) (E j)) (sub : ∀ j, E j ⊆ F.edgeFinset)
    (charge : ∀ j i, ∃ e ∈ E j, (P j).T.port i ∈ e)
    (loc : ∀ j, (P j).gaps → Fin (P j).T.k) (inj : ∀ j, Function.Injective (loc j)) (v : V) :
    (Finset.univ.filter fun z : Idx P ↦ (P z.1).T.port (loc z.1 z.2) = v).card ≤ F.degree v := by
  classical
  rw [←F.card_incidenceFinset_eq_degree]
  apply card_by_witness _ _ (fun z ↦ E z.1)
  · rintro ⟨i,a⟩ ha ⟨j,b⟩ hb ne
    by_cases eq : i = j
    · subst j
      have h := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      exact False.elim (ne (congrArg (Sigma.mk i) (inj i ((P i).T.port.injective h))))
    · exact sep eq
  · intro z hz
    obtain ⟨e,he,hv⟩ := charge z.1 (loc _ z.2)
    exact ⟨e,he,(F.mem_incidenceFinset ..).mpr ⟨mem_edgeFinset.mp (sub _ he),(Finset.mem_filter.mp hz).2 ▸ hv⟩⟩

theorem route_batch (R F : SimpleGraph V) (P : J → Pattern V) (f : V → Fin g) (E : J → Finset (Sym2 V))
    {K b ℓ σ r : ℕ} (fits : ∀ j, (P j).Fits f (hot F r) (E j) K)
    (sep : Pairwise fun i j ↦ Disjoint (E i) (E j)) (sub : ∀ j, E j ⊆ F.edgeFinset)
    (routes : ∀ c, Router R (Finset.univ.filter (f · = c)) b ℓ)
    (hσ : 0 < σ) (hd : σ+2+2*r ≤ b)
    (budget : 2*(2*F.edgeFinset.card)*ℓ/σ + ((hot F r).card+K) + K*(ℓ+1) ≤ b) :
    Nonempty (Allocation R (req P f) (target P (hot F r)) ℓ σ (2*r)) := by
  classical
  let q := req P f
  have cfg : Admissible R q (target P (hot F r)) b ℓ := by
    refine ⟨?_,?_,fun z _ ↦ routes _⟩
    · intro z v hv
      have hf := ((fits z.1).gap z.2.val z.2.prop).1
      rcases Request.mem_ends.mp hv with rfl|rfl
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf.symm⟩
    · intro z v hv; apply Finset.mem_union_right
      rcases Request.mem_ends.mp hv with rfl|rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have start (v : V) : (Finset.univ.filter fun z : Idx P ↦ (q z).src = v).card ≤ F.degree v :=
    load_at F P E sep sub (fun j ↦ (fits j).charge) (fun _ i ↦ i.val) (fun _ ↦ Subtype.val_injective) v
  have finish (v : V) : (Finset.univ.filter fun z : Idx P ↦ (q z).dst = v).card ≤ F.degree v :=
    load_at F P E sep sub (fun j ↦ (fits j).charge) (fun _ i ↦ i.val+1) (fun _ _ _ h ↦ Subtype.ext (add_right_cancel h)) v
  have count : Fintype.card (Idx P) ≤ 2*F.edgeFinset.card := calc
    _ = ∑ v : V, (Finset.univ.filter fun z : Idx P ↦ (q z).src = v).card := Finset.card_eq_sum_card_fiberwise (by simp)
    _ ≤ ∑ v, F.degree v := Finset.sum_le_sum fun v _ ↦ start v
    _ = _ := F.sum_degrees_eq_twice_card_edges
  apply allocate_of_counts (F := (hot F r).card+K) (M := K) cfg hσ _ _ _ hd
  · exact le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.div_le_div_right
      (Nat.mul_le_mul_right ℓ (Nat.mul_le_mul_left 2 count))) _) _) budget
  · intro v
    by_cases hv : v ∈ hot F r
    · have no1 : (Finset.univ.filter fun z : Idx P ↦ (q z).src = v) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
        ((fits z.1).gap z.2.val z.2.prop).2.1 (by change (q z).src ∈ _; rwa [(Finset.mem_filter.mp hz).2])
      have no2 : (Finset.univ.filter fun z : Idx P ↦ (q z).dst = v) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun z hz ↦
        ((fits z.1).gap z.2.val z.2.prop).2.2 (by change (q z).dst ∈ _; rwa [(Finset.mem_filter.mp hz).2])
      simp only [no1,no2,Finset.card_empty,Nat.zero_add,Nat.zero_le]
    · have h : F.degree v ≤ r := by simpa [hot] using hv
      exact (Nat.add_le_add (start v) (finish v)).trans (by omega)
  · intro z
    apply (Finset.card_le_card Finset.inter_subset_left).trans
    apply (Finset.card_union_le ..).trans (Nat.add_le_add_left _ _)
    exact Finset.card_image_le.trans (by simpa using (fits (q z).job).cap)
  · intro j
    let S := (Finset.univ : Finset (P j).gaps).image (fun t : (P j).gaps ↦ (⟨j,t⟩ : Idx P))
    have h : (Finset.univ.filter fun z : Idx P ↦ (q z).job = j) ⊆ S := by
      rintro ⟨u,t⟩ hz; have eq : u = j := (Finset.mem_filter.mp hz).2
      subst u; exact Finset.mem_image_of_mem _ (Finset.mem_univ t)
    exact (Finset.card_le_card h).trans ((Finset.card_image_le (s := Finset.univ) (f := fun t : (P j).gaps ↦ (⟨j,t⟩ : Idx P))).trans
      (by simpa using ((P j).gaps.card_le_univ.trans (by simpa using (fits j).cap))))

end EG184Work.Pure184
