import FormalConjecturesUtil

/-! # Flowers through original certificates

The indices are *original rows*, and their supports need not determine them. The
loss is charged with the maximum extension multiplicity `E`, not by counting one
arbitrary representative per support. No finiteness of the ambient host is needed.
-/

namespace Erdos571.Batch

open Finset

variable {I V B R : Type*}

open Classical in
/-- Distinct supports with constant pairwise intersection. -/
def Sunflower (v : I → Finset V) (S : Finset I) : Prop :=
  Set.InjOn v S ∧ ∃ K : Finset V, ∀ i ∈ S, ∀ j ∈ S, i ≠ j → v i ∩ v j = K

/-- The elementary Erdős--Rado bound for rank `r` and flower size `P`. -/
def flowerCost (P r : ℕ) : ℕ := r.factorial * (P - 1) ^ r

@[simp] theorem flowerCost_zero (P : ℕ) : flowerCost P 0 = 1 := by simp [flowerCost]

theorem flowerCost_succ (P r : ℕ) :
    flowerCost P (r + 1) = (P - 1) * (r + 1) * flowerCost P r := by
  simp only [flowerCost, Nat.factorial_succ, pow_succ]; ac_rfl

open Classical in
/-- Above the sunflower threshold times the extension multiplicity there is a
flower of *distinct* images witnessed by rows in `A`. -/
theorem exists_sunflower (A : Finset I) (v : I → Finset V) (r P E : ℕ)
    (rank : ∀ i ∈ A, (v i).card = r)
    (mult : ∀ t, (A.filter fun i ↦ v i = t).card ≤ E)
    (large : flowerCost P r * E < A.card) :
    ∃ S ⊆ A, P ≤ S.card ∧ Sunflower v S := by
  classical
  induction r generalizing A v with
  | zero =>
    have h : A.filter (fun i ↦ v i = ∅) = A := filter_eq_self.mpr fun i hi ↦
      card_eq_zero.mp (rank i hi)
    have := mult ∅
    rw [h] at this
    simp only [flowerCost_zero, one_mul] at large
    omega
  | succ r ih =>
    let pool := A.powerset.filter fun (s : Finset I) ↦ (s : Set I).PairwiseDisjoint v
    have hp : (∅ : Finset I) ∈ pool := by simp [pool]
    obtain ⟨D, hD, hmax⟩ := pool.exists_max_image Finset.card ⟨_, hp⟩
    obtain ⟨hDA, hsep⟩ := mem_filter.mp hD
    have hsub := mem_powerset.mp hDA
    have hne i (hi : i ∈ A) : (v i).Nonempty := card_pos.mp (by rw [rank i hi]; omega)
    by_cases hmany : P ≤ D.card
    · refine ⟨D, hsub, hmany, ?_, ∅, fun i hi j hj hij ↦ disjoint_iff_inter_eq_empty.mp
        (hsep hi hj hij)⟩
      intro i hi j hj he
      by_contra hij
      obtain ⟨x, hx⟩ := hne i (hsub hi)
      exact disjoint_left.mp (hsep hi hj hij) hx (he ▸ hx)
    let T := D.biUnion v
    have hit i (hi : i ∈ A) : ∃ x ∈ T, x ∈ v i := by
      by_contra! h
      have hiD : i ∉ D := fun him ↦ by
        obtain ⟨x, hx⟩ := hne i hi
        exact h x (mem_biUnion.mpr ⟨i, him, hx⟩) hx
      have hnew : insert i D ∈ pool := by
        apply mem_filter.mpr
        refine ⟨mem_powerset.mpr (insert_subset hi hsub), ?_⟩
        rw [coe_insert]
        exact hsep.insert fun j hj _ ↦ disjoint_left.mpr fun x hxi hxj ↦
          h x (mem_biUnion.mpr ⟨j, hj, hxj⟩) hxi
      have := hmax _ hnew
      rw [card_insert_of_notMem hiD] at this
      omega
    have hT : T.card ≤ (P - 1) * (r + 1) := calc
      _ ≤ D.card * (r + 1) := card_biUnion_le_card_mul _ _ _ fun i hi ↦ (rank i (hsub hi)).le
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    let fiber (x : V) := A.filter fun i ↦ x ∈ v i
    have heavy : ∃ x ∈ T, flowerCost P r * E < (fiber x).card := by
      by_contra! h
      have hcov : A ⊆ T.biUnion fiber := fun i hi ↦ by
        obtain ⟨x, hx, hxi⟩ := hit i hi
        exact mem_biUnion.mpr ⟨x, hx, mem_filter.mpr ⟨hi, hxi⟩⟩
      have hle := (card_le_card hcov).trans (card_biUnion_le_card_mul _ _ _ h)
      apply large.not_ge
      calc A.card ≤ T.card * (flowerCost P r * E) := hle
           _ ≤ _ := Nat.mul_le_mul_right _ hT
           _ = flowerCost P (r + 1) * E := by rw [flowerCost_succ]; ac_rfl
    obtain ⟨x, -, hx⟩ := heavy
    let w i := (v i).erase x
    have restore i (hi : i ∈ fiber x) : insert x (w i) = v i :=
      insert_erase (mem_filter.mp hi).2
    have hwr i (hi : i ∈ fiber x) : (w i).card = r := by
      rw [show w i = (v i).erase x from rfl, card_erase_of_mem (mem_filter.mp hi).2,
        rank i (mem_filter.mp hi).1]; omega
    have hwm (t : Finset V) : ((fiber x).filter fun i ↦ w i = t).card ≤ E := by
      refine (card_le_card (t := A.filter fun i ↦ v i = insert x t) ?_).trans (mult _)
      intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (restore i hi).symm.trans (congrArg _ he)⟩
    obtain ⟨S, hS, hP, hinj, K, hK⟩ := ih (fiber x) w hwr hwm hx
    refine ⟨S, hS.trans (filter_subset ..), hP, fun _ hi _ hj he ↦ hinj hi hj (congrArg (fun t : Finset V ↦ t.erase x) he),
      insert x K, ?_⟩
    intro i hi j hj hij
    rw [← restore i (hS hi), ← restore j (hS hj), ← hK i hi j hj hij]
    ext y; simp; tauto

/-- The centre is specified: a witness must contain that very original row. -/
def Through (A : Finset I) (v : I → Finset V) (P : ℕ) (i : I) : Prop :=
  ∃ S ⊆ A, i ∈ S ∧ P ≤ S.card ∧ Sunflower v S

open Classical in
/-- All but a bounded number of original rows are centres. In particular one
cannot replace `Through` by just finding a single large fibre somewhere. -/
theorem not_through_card_le (A : Finset I) (v : I → Finset V) (r P E : ℕ)
    (rank : ∀ i ∈ A, (v i).card = r)
    (mult : ∀ t, (A.filter fun i ↦ v i = t).card ≤ E) :
    (A.filter fun i ↦ ¬Through A v P i).card ≤ flowerCost P r * E := by
  classical
  let bad := A.filter fun i ↦ ¬Through A v P i
  by_contra! h
  obtain ⟨S,hS, hP, hf⟩ := exists_sunflower bad v r P E
    (fun i hi ↦ rank i (mem_filter.mp hi).1)
    (fun t ↦ (card_le_card (filter_subset_filter _ (filter_subset ..))).trans (mult t)) h
  have hSne : S.Nonempty := by
    by_cases hp : 0 < P
    · exact card_pos.mp (hp.trans_le hP)
    · -- At size zero the empty flower need not contain a centre, but a singleton always does.
      have he : bad.Nonempty := card_pos.mp (Nat.zero_le _ |>.trans_lt h)
      obtain ⟨i, hi⟩ := he
      exact False.elim ((mem_filter.mp hi).2 ⟨{i}, singleton_subset_iff.mpr (mem_filter.mp hi).1,
        mem_singleton_self _, by simp; omega, by simp [Sunflower]⟩)
  obtain ⟨i, hi⟩ := hSne
  exact (mem_filter.mp (hS hi)).2 ⟨S, hS.trans (filter_subset ..), hi, hP, hf⟩

open Classical in
/-- Bin of the given centre (all frozen cap data and all prescribed roots). -/
noncomputable def binAt (A : Finset I) (key : I → B) (b : B) := A.filter fun i ↦ key i = b

open Classical in
/-- Bounds the number of discarded *originals*, simultaneously in all bins. -/
theorem binned_loss (A : Finset I) (key : I → B) (v : I → Finset V) (r P E : ℕ)
    (rank : ∀ i ∈ A, (v i).card = r)
    (mult : ∀ b t, ((binAt A key b).filter fun i ↦ v i = t).card ≤ E) :
    (A.filter fun i ↦ ¬Through (binAt A key (key i)) v P i).card ≤
      (A.image key).card * (flowerCost P r * E) := by
  classical
  let bad b := (binAt A key b).filter fun i ↦ ¬Through (binAt A key b) v P i
  refine (card_le_card (t := (A.image key).biUnion bad) ?_).trans
    (card_biUnion_le_card_mul _ _ _ fun b _ ↦
      not_through_card_le _ _ _ _ _ (fun i hi ↦ rank i (mem_filter.mp hi).1) (mult b))
  intro i hi
  obtain ⟨him, h⟩ := mem_filter.mp hi
  exact mem_biUnion.mpr ⟨key i, mem_image_of_mem _ him, mem_filter.mpr ⟨mem_filter.mpr ⟨him,rfl⟩, h⟩⟩

open Classical in
/-- Uniformize the component (or any finite next-state colour) *after* resolving
flowers through the surviving originals. With `c` colours one pays at most a factor
`c` in addition to the additive binned loss. The sets of colours may overlap. -/
theorem uniform_through {C : Type*} (A : Finset I) (key : I → B) (v : I → Finset V)
    (r P E q : ℕ) (colors : Finset C) (good : I → C → Prop)
    (rank : ∀ i ∈ A, (v i).card = r)
    (mult : ∀ b t, ((binAt A key b).filter fun i ↦ v i = t).card ≤ E)
    (resolve : ∀ i ∈ A, Through (binAt A key (key i)) v P i → ∃ c ∈ colors, good i c)
    (large : (A.image key).card * (flowerCost P r * E) + colors.card * q < A.card) :
    ∃ c ∈ colors, q < (A.filter fun i ↦ good i c).card := by
  classical
  let bad := A.filter fun i ↦ ¬Through (binAt A key (key i)) v P i
  let cls c := A.filter fun i ↦ good i c
  have cov : A ⊆ bad ∪ colors.biUnion cls := by
    intro i hi
    by_cases h : Through (binAt A key (key i)) v P i
    · obtain ⟨c, hc, hgood⟩ := resolve i hi h
      exact mem_union_right _ (mem_biUnion.mpr ⟨c, hc, mem_filter.mpr ⟨hi, hgood⟩⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
  by_contra! h
  exact large.not_ge ((card_le_card cov).trans ((card_union_le ..).trans
    (Nat.add_le_add (binned_loss _ _ _ _ _ _ rank mult) (card_biUnion_le_card_mul _ _ _ h))))

/-- On rows using disjoint position types, equal host labels have equal roles. -/
def TypedOn (A : Finset I) (val : I → R → V) : Prop :=
  ∀ ⦃i⦄, i ∈ A → ∀ ⦃j⦄, j ∈ A → ∀ ⦃r s⦄, val i r = val j s → r = s

/-- A pinned role has the same image in every member of the flower. -/
def Pinned (S : Finset I) (val : I → R → V) (r : R) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, val i r = val j r

open Classical in
noncomputable def support (roles : Finset R) (val : I → R → V) (i : I) : Finset V :=
  roles.image (val i)

open Classical in
theorem support_card {A : Finset I} {val : I → R → V} (typed : TypedOn A val)
    (roles : Finset R) {i : I} (hi : i ∈ A) : (support roles val i).card = roles.card :=
  card_image_of_injective _ fun _ _ he ↦ typed hi hi he

/-- On a sunflower of typed supports, a collision at a role pins that role in every row. -/
theorem pinned_or_injOn {roles : Finset R} {S : Finset I} {val : I → R → V}
    (typed : TypedOn S val) (hf : Sunflower (support roles val) S) {r : R} (hr : r ∈ roles) :
    Pinned S val r ∨ Set.InjOn (fun i ↦ val i r) S := by
  classical
  apply or_iff_not_imp_right.mpr
  intro hn
  obtain ⟨i,hi,j,hj,he,hne⟩ : ∃ i ∈ S, ∃ j ∈ S, val i r = val j r ∧ i ≠ j := by
    simpa only [Set.InjOn, mem_coe, not_forall, exists_prop, Classical.not_imp] using hn
  obtain ⟨-, K, hK⟩ := hf
  have hx : val i r ∈ K := by
    rw [← hK i hi j hj hne]; exact mem_inter.mpr ⟨mem_image_of_mem _ hr, he ▸ mem_image_of_mem _ hr⟩
  have fixed (l : I) (hl : l ∈ S) : val i r = val l r := by
    by_cases h : i = l
    · rw [h]
    have := (mem_inter.mp (hK i hi l hl h ▸ hx)).2
    obtain ⟨s, -, hs⟩ := mem_image.mp this
    obtain rfl : s = r := typed hl hi hs
    exact hs.symm
  exact fun a ha b hb ↦ (fixed a ha).symm.trans (fixed b hb)

/-- Distinct supports: not all coordinates can be pinned. -/
theorem exists_unpinned {roles : Finset R} {S : Finset I} {val : I → R → V}
    (hf : Sunflower (support roles val) S) (htwo : 1 < S.card) :
    ∃ r ∈ roles, ¬Pinned S val r := by
  classical
  by_contra! h
  obtain ⟨i,hi,j,hj,hne⟩ := one_lt_card.mp htwo
  exact hne (hf.1 hi hj (image_congr fun r hr ↦ h r hr i hi j hj))

end Erdos571.Batch
