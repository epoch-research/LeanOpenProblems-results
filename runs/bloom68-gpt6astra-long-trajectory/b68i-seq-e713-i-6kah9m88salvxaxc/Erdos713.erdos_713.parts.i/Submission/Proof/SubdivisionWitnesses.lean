import Submission.Proof.SubdivisionBasic

/-! # Heavy pairs, light pairs, and globally distinct actual witnesses -/
set_option autoImplicit false
set_option maxHeartbeats 0
open Finset Fintype
namespace Subdivision
variable {α : Type*} [Fintype α] [DecidableEq α]
variable (G : SimpleGraph α) [DecidableRel G.Adj]

/-- Actual common neighbors in the host. -/
def common (x y : α) : Finset α := G.neighborFinset x ∩ G.neighborFinset y

@[simp] lemma mem_common {x y v : α} :
    v ∈ common G x y ↔ G.Adj x v ∧ G.Adj y v := by simp [common]

lemma common_comm (x y : α) : common G x y = common G y x := inter_comm _ _

/-- A spanning heavy-pair graph; vertices outside `U` are isolates. -/
def heavy (t : ℕ) (U : Finset α) : SimpleGraph α where
  Adj x y := x ≠ y ∧ x ∈ U ∧ y ∈ U ∧ t.choose 2 ≤ #(common G x y)
  symm := ⟨by intro x y h; exact ⟨h.1.symm, h.2.2.1, h.2.1, by simpa [common_comm] using h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The light graph is on ALL original vertices, not the subtype `U`. -/
def light (t : ℕ) (U : Finset α) : SimpleGraph α where
  Adj x y := x ≠ y ∧ x ∈ U ∧ y ∈ U ∧ 0 < #(common G x y) ∧ #(common G x y) < t.choose 2
  symm := ⟨by
    intro x y h
    exact ⟨h.1.symm, h.2.2.1, h.2.1, by simpa [common_comm] using h.2.2.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (t : ℕ) (U : Finset α) : DecidableRel (heavy G t U).Adj :=
  inferInstanceAs (DecidableRel fun x y => x ≠ y ∧ x ∈ U ∧ y ∈ U ∧
    t.choose 2 ≤ #(common G x y))

instance (t : ℕ) (U : Finset α) : DecidableRel (light G t U).Adj :=
  inferInstanceAs (DecidableRel fun x y => x ≠ y ∧ x ∈ U ∧ y ∈ U ∧
    0 < #(common G x y) ∧ #(common G x y) < t.choose 2)

lemma light_isolates {t : ℕ} {U : Finset α} {x y : α} (hx : x ∉ U) :
    ¬ (light G t U).Adj x y := fun h => hx h.2.1

omit [Fintype α] [DecidableEq α] in
/-- An actual clique of order at least two in a shore-supported graph lies in the shore. -/
lemma clique_subset_shore {H : SimpleGraph α} {t : ℕ} (ht : 2 ≤ t)
    {U C : Finset α} (hH : ∀ {x y}, H.Adj x y → x ∈ U)
    (hC : H.IsNClique t C) : C ⊆ U := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := C.exists_mem_ne (by rw [hC.card_eq]; omega) x
  exact hH (hC.isClique hx hy hxy.symm)

/-- Witness pools for pairs of branch indices. -/
def pool {t : ℕ} (b : Fin t → α) (p : ProperPair t) : Finset α :=
  univ.filter fun v => ∀ i ∈ p.val, G.Adj (b i) v

omit [DecidableEq α] in
@[simp] lemma mem_pool {t : ℕ} {b : Fin t → α} {p : ProperPair t} {v : α} :
    v ∈ pool G b p ↔ ∀ i ∈ p.val, G.Adj (b i) v := by simp [pool]

lemma pool_pair {t : ℕ} (b : Fin t → α) (p : ProperPair t) {i j : Fin t}
    (hp : p.val = {i,j}) : pool G b p = common G (b i) (b j) := by
  ext v; simp [mem_pool, hp]

variable {G}

/-- A heavy clique yields a genuine globally injective subdivision by finite Hall.
The pools have `choose t 2` roots, not just one root per edge independently. -/
lemma hasCopy_of_heavy_clique {t : ℕ} (ht : 2 ≤ t) {U V C : Finset α}
    (hUV : G.IsBipartiteWith (U : Set α) V)
    (hC : (heavy G t U).IsNClique t C) : HasCopy G U V t := by
  classical
  have hCU := clique_subset_shore (H := heavy G t U) ht (fun h => h.2.1) hC
  obtain ⟨b, hb, hbC, hbH⟩ := enumerate_clique hC
  have hP (p : ProperPair t) : Fintype.card (ProperPair t) ≤ #(pool G b p) := by
    obtain ⟨i, j, hij, hp⟩ := card_eq_two.1 p.property
    rw [card_properPair, pool_pair G b p hp]
    exact (hbH hij).2.2.2
  obtain ⟨w, hw, hwP⟩ := distinct_representatives (pool G b) hP
  apply hasCopy_of_witnesses hUV.disjoint b w hb hw (fun i => hCU (hbC i))
  · intro p
    obtain ⟨i, hi⟩ := card_pos.1 (by rw [p.property]; omega : 0 < p.val.card)
    exact hUV.mem_of_mem_adj (hCU (hbC i)) ((mem_pool G).1 (hwP p) i hi)
  · exact fun p => (mem_pool G).1 (hwP p)

/-- Forbidding a neighborhood triple ensures that independently chosen actual
edge witnesses cannot collide. Distinct pairs with the same witness would each
be a two-element subset of the same set of size at most two. -/
lemma hasCopy_of_clean_light_clique {t : ℕ} (ht : 2 ≤ t) {U V C : Finset α}
    (hUV : G.IsBipartiteWith (U : Set α) V)
    (hC : (light G t U).IsNClique t C)
    (hclean : ∀ v, (C ∩ G.neighborFinset v).card ≤ 2) : HasCopy G U V t := by
  classical
  have hCU := clique_subset_shore (H := light G t U) ht (fun h => h.2.1) hC
  obtain ⟨b, hb, hbC, hbH⟩ := enumerate_clique hC
  have hP (p : ProperPair t) : (pool G b p).Nonempty := by
    obtain ⟨i, j, hij, hp⟩ := card_eq_two.1 p.property
    rw [pool_pair G b p hp, ← card_pos]
    exact (hbH hij).2.2.2.1
  choose w hwP using hP
  have hwadj : ∀ p, ∀ i ∈ p.val, G.Adj (b i) (w p) := fun p => (mem_pool G).1 (hwP p)
  have himage (p : ProperPair t) : p.val.image b = C ∩ G.neighborFinset (w p) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
      exact mem_inter.2 ⟨hbC i, by simpa using (hwadj p i hi).symm⟩
    · rw [card_image_of_injective _ hb, p.property]
      exact hclean _
  have hw : Function.Injective w := by
    intro p q hpq
    apply Subtype.ext
    apply Finset.image_injective hb
    rw [himage p, himage q, hpq]
  apply hasCopy_of_witnesses hUV.disjoint b w hb hw (fun i => hCU (hbC i))
  · intro p
    obtain ⟨i, hi⟩ := card_pos.1 (by rw [p.property]; omega : 0 < p.val.card)
    exact hUV.mem_of_mem_adj (hCU (hbC i)) (hwadj p i hi)
  · exact hwadj

end Subdivision
