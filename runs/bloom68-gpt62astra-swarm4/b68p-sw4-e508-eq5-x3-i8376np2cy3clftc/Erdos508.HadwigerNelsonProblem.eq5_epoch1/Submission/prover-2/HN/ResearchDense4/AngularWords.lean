import Submission.HN.ResearchDense4.AngularFinite
import Submission.HN.ResearchDense4.AngularTopology


namespace HN4.Angular
open Set Filter DenseOpenHex
open scoped Topology
open Fin.NatCast
variable {X : Type*} [TopologicalSpace X]


def wordLocus (e : Fin 6 → X ≃ₜ X) (s : ℕ → Set X) (w : Word) : Set X :=
  ⋂ j : Fin 6, e j ⁻¹' s (slot w j)

private def pack (d : Fin 6 → Fin 3) : Word :=
  ⟨(d 0 + 3*(d 1 : Nat) + 9*(d 2 : Nat) + 27*(d 3 : Nat) + 81*(d 4 : Nat) + 243*(d 5 : Nat)) % 729,
    Nat.mod_lt _ (by decide)⟩

private theorem slot_pack (d : Fin 6 → Fin 3) (j : Fin 6) : slot (pack d) j = d j := by
  have h0 := (d 0).isLt; have h1 := (d 1).isLt; have h2 := (d 2).isLt
  have h3 := (d 3).isLt; have h4 := (d 4).isLt; have h5 := (d 5).isLt
  fin_cases j <;> norm_num [slot,pack] <;> first
  | change _ = (d 0).val; omega
  | change _ = (d 1).val; omega
  | change _ = (d 2).val; omega
  | change _ = (d 3).val; omega
  | change _ = (d 4).val; omega
  | change _ = (d 5).val; omega


private theorem slot_cast (w : Word) (j : Nat) : slot w ((j : Fin 6) : Nat) = slot w j := by
  simp [slot,Fin.val_natCast]

theorem dense_word_loci (e : Fin 6 → X ≃ₜ X) (s : ℕ → Set X)
    (ho : IsOpen (⋃ k : Fin 3, s k)) (hd : Dense (⋃ k : Fin 3, s k)) :
    Dense (⋃ w, wordLocus e s w) := by
  classical
  apply (regular_orbit_open_dense e ho hd).2.mono
  intro x hx
  have H (j : Fin 6) : ∃ k : Fin 3, e j x ∈ s k := mem_iUnion.mp (mem_iInter.mp hx j)
  choose d h using H
  exact mem_iUnion.mpr ⟨pack d,mem_iInter.mpr fun j => by simpa [slot_pack] using h j⟩


theorem word_chain_to_turn [PreconnectedSpace X] (e : Fin 6 → X ≃ₜ X)
    (act : ∀ i j x, e (i+j) x = e j (e i x)) (s : ℕ → Set X)
    (hd : Dense (⋃ w, wordLocus e s w)) {w : Word} (hw : (wordLocus e s w).Nonempty) :
    Relation.ReflTransGen (Touch (wordLocus e s)) w (turn w) := by
  apply closure_chain _ hd hw
  obtain ⟨x,hx⟩ := hw
  refine ⟨e 5 x,mem_iInter.mpr fun j => ?_⟩
  have ht (k : Fin 6) : slot (turn w) ((k+1 : Fin 6) : Nat) = slot w k := by
    simpa only [Fin.val_add, Fin.val_one, slot, Nat.mod_mod] using slot_turn_next w k
  have he : (5 + j : Fin 6) + 1 = j := by omega
  change e j (e 5 x) ∈ s (slot (turn w) j)
  rw [← act, ← he, ht, he]
  exact mem_iInter.mp hx (5+j)


theorem no_complementary_traces [ConnectedSpace X] (e : Fin 6 → X ≃ₜ X)
    (act : ∀ i j x, e (i+j) x = e j (e i x)) (s : ℕ → Set X)
    (ho : IsOpen (⋃ k : Fin 3, s k)) (hd : Dense (⋃ k : Fin 3, s k))
    (hadj : ∀ x k, x ∈ s k → e 1 x ∉ s k)
    (hgap : ∀ x k, k = 1 ∨ k = 2 → x ∈ closure (s k) → e 1 x ∉ closure (s k))
    (hopp : ∀ x, x ∈ closure (s 1) → e 3 x ∉ closure (s 2)) : False := by
  let A := wordLocus e s
  have HD := dense_word_loci e s ho hd
  have memslot {w x} (hx : x ∈ A w) (j : ℕ) : e (j : Fin 6) x ∈ s (slot w j) := by
    simpa only [mem_preimage,slot_cast] using mem_iInter.mp hx (j : Fin 6)
  have clslot {w x} (hx : x ∈ closure (A w)) (j : ℕ) :
      e (j : Fin 6) x ∈ closure (s (slot w j)) :=
    closure_minimal (t := e (j : Fin 6) ⁻¹' closure (s (slot w j))) (fun y (hy : y ∈ A w) => subset_closure (memslot hy j))
      (isClosed_closure.preimage (e (j : Fin 6)).continuous) hx
  have ok {w} (hn : (A w).Nonempty) : valid w = true := by
    obtain ⟨x,hx⟩ := hn
    apply List.all_eq_true.mpr
    intro j _
    have h1 := memslot hx (j+1)
    have h3 := clslot (subset_closure hx) (j+3)
    rw [Nat.cast_add,Nat.cast_one,act] at h1
    rw [Nat.cast_add,Nat.cast_ofNat,act] at h3
    have hn₁ : slot w j ≠ slot w (j+1) := fun hh => hadj _ _ (memslot hx j) (hh ▸ h1)
    have hn₂ : ¬(slot w j = 1 ∧ slot w (j+3) = 2) := by
      rintro ⟨h,g⟩
      exact hopp _ (h ▸ subset_closure (memslot hx j)) (g ▸ h3)
    simp; tauto
  have sw {v w} (h : Touch A v w) : switchOK v w = true := by
    obtain ⟨x,hv,hw⟩ := h
    have H (j t : Nat) (hh : slot v j = t ∨ slot w j = t) : e (j : Fin 6) x ∈ closure (s t) := by
      rcases hh with h | h
      · simpa only [← h] using clslot hv j
      · simpa only [← h] using clslot hw j
    have K (j t) (ht : t = 1 ∨ t = 2) : ¬(has v w j t = true ∧ has v w (j+1) t = true) := by
      rintro ⟨a,b⟩
      have hB := H _ _ (by simpa [has] using b)
      rw [Nat.cast_add,Nat.cast_one,act] at hB
      exact hgap _ _ ht (H _ _ (by simpa [has] using a)) hB
    have O (j) : ¬(has v w j 1 = true ∧ has v w (j+3) 2 = true) := by
      rintro ⟨a,b⟩
      have hB := H _ _ (by simpa [has] using b)
      rw [Nat.cast_add,Nat.cast_ofNat,act] at hB
      exact hopp _ (H _ _ (by simpa [has] using a)) hB
    apply List.all_eq_true.mpr
    intro j _
    simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
    exact ⟨⟨(K j 1 (Or.inl rfl)) ∘ (Bool.and_eq_true _ _).mp,(K j 2 (Or.inr rfl)) ∘ (Bool.and_eq_true _ _).mp⟩,(O j) ∘ (Bool.and_eq_true _ _).mp⟩
  obtain ⟨x,hx⟩ := HD.nonempty
  obtain ⟨w,hw⟩ := mem_iUnion.mp hx
  have chain := word_chain_to_turn e act s HD ⟨x,hw⟩
  apply no_chain_to_turn w (ok ⟨x,hw⟩)
  have lift {b} (c : Relation.ReflTransGen (Touch A) w b) : Chain w b := by
    induction c with
    | refl => exact .refl _
    | tail _ h ih =>
      exact .snoc ih (ok (closure_nonempty_iff.mp (h.mono inter_subset_left)))
        (ok (closure_nonempty_iff.mp (h.mono inter_subset_right))) (sw h)
  exact lift chain
end HN4.Angular
