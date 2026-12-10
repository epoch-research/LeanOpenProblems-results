import Submission.Gadget22

/-! # Filling collared diamond pages with preassigned one- or two-endpoint reservations -/
namespace Erdos713.Collar
open SimpleGraph Finset
open scoped Classical

variable {A J : Type*}

noncomputable def ends (z : A × A) : Finset A := {z.1,z.2}

/-- A finite packing lemma. Each request `i` has a disjoint capsule `P i` of size at most two.
If an admissible pair of labels can be found outside every bounded blocker disjoint from the
capsule, realize *all* requests with vertex-disjoint pairs outside a common forbidden `base`. -/
theorem reserve_fill [Fintype J] (base : Finset A) (P : J → Finset A) (ok : J → A × A → Prop)
    (small : ∀ i, (P i).card ≤ 2) (pre : ∀ i, Disjoint (P i) base)
    (apart : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (flex : ∀ i (B : Finset A), B.card ≤ base.card + 4*Fintype.card J → Disjoint (P i) B →
      ∃ z : A × A, ok i z ∧ Disjoint (ends z) B) :
    ∃ Z : J → A × A, (∀ i, ok i (Z i)) ∧ (∀ i, Disjoint (ends (Z i)) base) ∧
      ∀ i j, i ≠ j → Disjoint (ends (Z i)) (ends (Z j)) := by
  classical
  let ban (i : J) := base ∪ (univ.erase i).biUnion P
  have bdis (i : J) : Disjoint (P i) (ban i) := by
    refine Finset.disjoint_union_right.mpr ⟨pre i, ?_⟩
    exact (disjoint_biUnion_right ..).mpr fun j hj ↦ apart _ _ (mem_erase.mp hj).1.symm
  have ban_size (i : J) : (ban i).card ≤ base.card + 2 * Fintype.card J := by
    calc (ban i).card ≤ base.card + ((univ.erase i).biUnion P).card := card_union_le ..
      _ ≤ base.card + (univ.erase i).card * 2 := Nat.add_le_add_left
        (card_biUnion_le_card_mul _ _ _ fun j _ ↦ small j) _
      _ ≤ _ := by have := card_le_univ (univ.erase i); omega
  have happens (S : Finset J) : ∃ Z : J → A × A,
      (∀ i ∈ S, ok i (Z i) ∧ Disjoint (ends (Z i)) (ban i)) ∧
      ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (ends (Z i)) (ends (Z j)) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨fun i ↦ (flex i ∅ (by simp) (by simp)).choose, by simp⟩
    | @insert i S hi ih =>
      obtain ⟨Z, hZ, hpair⟩ := ih
      let U := S.biUnion fun j ↦ ends (Z j)
      have us : U.card ≤ Fintype.card J * 2 := (card_biUnion_le_card_mul _ _ _
        (fun _ _ ↦ card_le_two)).trans (Nat.mul_le_mul_right 2 (card_le_univ S))
      have ub : Disjoint (P i) U := by
        apply (disjoint_biUnion_right ..).mpr
        intro j hj
        have hji : i ∈ univ.erase j := mem_erase.mpr ⟨fun he ↦ hi (he ▸ hj), mem_univ _⟩
        exact Disjoint.symm <| Finset.disjoint_of_subset_right
          ((Finset.subset_biUnion_of_mem P hji).trans (Finset.subset_union_right (s₂ := _))) (hZ j hj).2
      have bs : (ban i ∪ U).card ≤ base.card + 4*Fintype.card J := by
        have := card_union_le (ban i) U
        have := ban_size i
        omega
      obtain ⟨z,hz,hd⟩ := flex i _ bs (disjoint_union_right.mpr ⟨bdis i,ub⟩)
      obtain ⟨hz₁,hz₂⟩ := disjoint_union_right.mp hd
      have dz (j) (hj : j ∈ S) : Disjoint (ends z) (ends (Z j)) :=
        Finset.disjoint_of_subset_right (Finset.subset_biUnion_of_mem (fun u ↦ ends (Z u)) hj) hz₂
      refine ⟨Function.update Z i z, ?_, ?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl | h
        · simpa using And.intro hz hz₁
        · have hne : j ≠ i := fun e ↦ hi (e ▸ h)
          simpa [Function.update_of_ne hne] using hZ j h
      · intro j hj j' hj' hne
        rcases mem_insert.mp hj with rfl | h
        · have h' := (mem_insert.mp hj').resolve_left hne.symm
          simpa [Function.update_of_ne hne.symm] using dz _ h'
        · have hjne : j ≠ i := fun e ↦ hi (e ▸ h)
          rcases mem_insert.mp hj' with rfl | h'
          · simpa [Function.update_of_ne hjne] using (dz _ h).symm
          · have hj'ne : j' ≠ i := fun e ↦ hi (e ▸ h')
            simpa [Function.update_of_ne hjne, Function.update_of_ne hj'ne] using hpair j h j' h' hne
  obtain ⟨Z,hZ,hpair⟩ := happens univ
  exact ⟨Z,fun i ↦ (hZ i (mem_univ _)).1,fun i ↦
    (disjoint_union_right.mp (hZ i (mem_univ _)).2).1,fun i j ↦ hpair i (mem_univ _) j (mem_univ _)⟩

/-- Required three edges on the path inside one page. -/
def Page (G : SimpleGraph A) (r a : A) (z : A × A) : Prop :=
  G.Adj r z.1 ∧ G.Adj z.1 z.2 ∧ G.Adj z.2 a

def Fillable (G : SimpleGraph A) (r a : A) (S : Finset A) (m : ℕ) : Prop :=
  ∀ B : Finset A, B.card ≤ m → Disjoint S B →
    ∃ z, Page G r a z ∧ Disjoint (ends z) B

lemma fillable_both {G : SimpleGraph A} {r a s t : A} {S : Finset A} {m : ℕ}
    (hs : s ∈ S) (ht : t ∈ S) (edge : Page G r a (s,t)) : Fillable G r a S m := by
  classical
  intro B _ h
  exact ⟨(s,t),edge, h.mono_left (by simpa [ends,insert_subset_iff] using And.intro hs ht)⟩

/-- Reserving just the near endpoint suffices if the other endpoint can be rerouted. -/
lemma fillable_near [Fintype A] {G : SimpleGraph A} {r a s : A} {S : Finset A} {m : ℕ}
    (hs : s ∈ S) (hr : G.Adj r s) (h : m < Fintype.card (G.commonNeighbors s a)) :
    Fillable G r a S m := by
  classical
  intro B hB hSB
  have lt : B.card < (G.commonNeighbors s a).toFinset.card :=
    lt_of_le_of_lt hB (by simpa only [Set.toFinset_card] using h)
  obtain ⟨t,ht,htB⟩ := exists_mem_notMem_of_card_lt_card lt
  have ht' := G.mem_commonNeighbors.mp (Set.mem_toFinset.mp ht)
  refine ⟨(s,t), ⟨hr, ht'.1, ht'.2.symm⟩, disjoint_left.mpr ?_⟩
  simpa [ends] using And.intro (disjoint_left.mp hSB hs) htB

/-- Reserving just the far endpoint suffices if the near endpoint can be rerouted. -/
lemma fillable_far [Fintype A] {G : SimpleGraph A} {r a t : A} {S : Finset A} {m : ℕ}
    (ht : t ∈ S) (ha : G.Adj t a) (h : m < Fintype.card (G.commonNeighbors r t)) :
    Fillable G r a S m := by
  classical
  intro B hB hSB
  have lt : B.card < (G.commonNeighbors r t).toFinset.card :=
    lt_of_le_of_lt hB (by simpa only [Set.toFinset_card] using h)
  obtain ⟨s,hs,hsB⟩ := exists_mem_notMem_of_card_lt_card lt
  have hs' := G.mem_commonNeighbors.mp (Set.mem_toFinset.mp hs)
  refine ⟨(s,t), ⟨hs'.1, hs'.2.symm, ha⟩, disjoint_left.mpr ?_⟩
  simpa [ends] using And.intro hsB (disjoint_left.mp hSB ht)

/-- Bridge for a restoring routine (e.g. at a fat turn) stated with actual endpoint avoidance. -/
lemma fillable_of_paths {G : SimpleGraph A} {r a : A} {S : Finset A} {m T : ℕ} (hm : m ≤ T)
    (restore : ∀ B : Finset A, B.card ≤ T → Disjoint B S →
      ∃ s t, G.Adj r s ∧ G.Adj s t ∧ G.Adj t a ∧ s ∉ B ∧ t ∉ B ∧ S ⊆ {s,t}) :
    Fillable G r a S m := by
  intro B hB hd
  obtain ⟨s,t,h₁,h₂,h₃,hs,ht,_⟩ := restore B (hB.trans hm) hd.symm
  exact ⟨(s,t),⟨h₁,h₂,h₃⟩,disjoint_left.mpr (by simpa [ends] using And.intro hs ht)⟩

private def pick (Z : J → A × A) (x : J × Bool) : A :=
  if x.2 then (Z x.1).2 else (Z x.1).1

private lemma pick_mem (Z : J → A × A) (x : J × Bool) : pick Z x ∈ ends (Z x.1) := by
  rcases x with ⟨j,t⟩; cases t <;> simp [pick,ends]

private lemma pick_injective (Z : J → A × A) (hz : ∀ i, (Z i).1 ≠ (Z i).2)
    (hd : ∀ i j, i ≠ j → Disjoint (ends (Z i)) (ends (Z j))) : Function.Injective (pick Z) := by
  rintro ⟨i,t⟩ ⟨j,s⟩ eq
  by_cases he : i = j
  · subst j
    cases t <;> cases s <;> simp_all [pick]; exact hz i eq.symm
  · exact False.elim <| disjoint_left.mp (hd i j he) (pick_mem Z (i,t)) (eq ▸ pick_mem Z (j,s))

variable {P L I : Type*} {k : ℕ}

private def code : V P L I k → ((Ctr P L I ⊕ I) ⊕ Ctr P L I) ⊕ ((Ctr P L I × Fin k) × Bool)
  | .root c   => .inl (.inl (.inl c))
  | .port e   => .inl (.inl (.inr e))
  | .anchor c => .inl (.inr c)
  | .near c i => .inr ((c,i),false)
  | .far c i  => .inr ((c,i),true)

private lemma code_injective : Function.Injective (code (P:=P) (L:=L) (I:=I) (k:=k)) := by
  intro v w he
  cases v <;> cases w <;> simp_all [code]

variable [Fintype P] [Fintype L] [Fintype I]

noncomputable def fixedSet (core : Ctr P L I ⊕ I → A) (a : Ctr P L I → A) : Finset A :=
  univ.image core ∪ univ.image a

def fillBound (P L I : Type*) [Fintype P] [Fintype L] [Fintype I] (k : ℕ) : ℕ :=
  Fintype.card (Ctr P L I ⊕ I) + Fintype.card (Ctr P L I) + 4*Fintype.card (Ctr P L I × Fin k)

/-- Finish a collared-diamond embedding after the finite core (including all ports and anchors)
and pairwise-disjoint reserved page footprints have been found. This rule does not ask that the
preassigned two *original* page endpoints be disjoint when one is allowed to reroute. -/
theorem copy_of_frames {G : SimpleGraph A} (X : I → P) (Y : I → L)
    (core : Ctr P L I ⊕ I → A) (a : Ctr P L I → A)
    (hc : Function.Injective core) (ha : Function.Injective a)
    (hca : ∀ v c, core v ≠ a c)
    (spine : ∀ c, G.Adj (core (.inl c)) (a c))
    (leg : ∀ e h, G.Adj (core (.inl (.point (X e)))) (core (.inl (.post e h))))
    (split : ∀ e h, G.Adj (core (.inl (.post e h))) (core (.inr e)))
    (endWire : ∀ e, G.Adj (core (.inr e)) (core (.inl (.line (Y e)))))
    (S : Ctr P L I × Fin k → Finset A) (hs : ∀ i, (S i).card ≤ 2)
    (sep : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (hb : ∀ i, Disjoint (S i) (fixedSet core a))
    (hf : ∀ i, Fillable G (core (.inl i.1)) (a i.1) (S i) (fillBound P L I k)) :
    (gadget X Y k) ⊑ G := by
  classical
  let J := Ctr P L I × Fin k
  have cap : (fixedSet core a).card + 4*Fintype.card J ≤ fillBound P L I k := by
    apply Nat.add_le_add_right
    exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (card_le_univ _))
      (card_image_le.trans (card_le_univ _)))
  obtain ⟨Z, z_ok, z_free, z_pair⟩ := reserve_fill (fixedSet core a) S
    (fun i ↦ Page G (core (.inl i.1)) (a i.1)) hs hb sep (fun i B Bcap dis ↦ hf i B (Bcap.trans cap) dis)
  have ini : Function.Injective (Sum.elim core a) := hc.sumElim ha hca
  have inc : ∀ y, Sum.elim core a y ∈ fixedSet core a := by rintro (v|c) <;> simp [fixedSet]
  have inz := pick_injective Z (fun i ↦ (z_ok i).2.1.ne) z_pair
  have cross : ∀ v j, Sum.elim core a v ≠ pick Z j := fun v j he ↦
    disjoint_left.mp (z_free j.1) (pick_mem Z j) (he ▸ inc v)
  let f := (Sum.elim (Sum.elim core a) (pick Z)) ∘ code (P:=P) (L:=L) (I:=I) (k:=k)
  have inf : Function.Injective f := (ini.sumElim inz cross).comp code_injective
  exact ⟨copy_of_labels f inf spine (fun c i ↦ (z_ok (c,i)).1) (fun c i ↦ (z_ok (c,i)).2.1)
    (fun c i ↦ (z_ok (c,i)).2.2) leg split endWire⟩

end Erdos713.Collar
