import Submission.Count

/-! Counting by injective codes. A pair is usable in a frame if its labels
are distinct, have a unique common neighbour, and are *not* an ordinary edge.
The last test will ensure injectivity between the two parts of the split. -/

namespace E713.Frame
open Finset SimpleGraph
noncomputable section
variable {T U V : Type*} [Fintype T] [Fintype U] [Fintype V]

open Classical in
def cnt (P : T → Prop) : ℕ := (univ.filter P).card

open Classical in
theorem cnt_card (P : T → Prop) : cnt P = Fintype.card {t // P t} := by
  classical rw [Fintype.card_subtype]; rfl

open Classical in
theorem cnt_sum (P : T → Prop) : cnt P = ∑ t, if P t then 1 else 0 := card_filter _ _

open Classical in
theorem cnt_prod (P : T → U → Prop) :
    cnt (fun t : T × U => P t.1 t.2) = ∑ x, ∑ y, if P x y then 1 else 0 := by
  rw [cnt_sum, ← univ_product_univ]; exact sum_product' _ _ (fun x y => if P x y then (1 : ℕ) else 0)

/-- Charge a set of objects to exceptional base labels and a fixed amount of
additional information. No independence of the base labels is assumed. -/
theorem charge (P : T → Prop) (B : U → Prop) (b : T → U) (v : T → V)
    (hb : ∀ t, P t → B (b t))
    (hi : ∀ t u, P t → P u → b t = b u → v t = v u → t = u) :
    cnt P ≤ cnt B * Fintype.card V := by
  classical
  let f (t : {t // P t}) : {u // B u} × V := (⟨b t, hb _ t.prop⟩, v t)
  rw [cnt_card, cnt_card, ← Fintype.card_prod]
  apply Fintype.card_le_of_injective f
  intro t u h
  exact Subtype.ext (hi _ _ t.prop u.prop (congrArg (fun z => z.1.val) h) (congrArg Prod.snd h))

/-- Union bound for imposing a family of tests on current survivors. -/
theorem impose (P : T → Prop) (A : U → T → Prop) (L : ℕ)
    (h : ∀ i, cnt (fun t => P t ∧ ¬ A i t) ≤ L) :
    cnt P ≤ cnt (fun t => P t ∧ ∀ i, A i t) + Fintype.card U * L := by
  classical
  have hp (t : T) : (if P t then 1 else 0 : ℕ) ≤
      (if P t ∧ ∀ i, A i t then 1 else 0) + ∑ i, if P t ∧ ¬ A i t then 1 else 0 := by
    by_cases ht : P t <;> simp only [ht, true_and, false_and, if_true, if_false, Nat.zero_le]
    by_cases ha : ∀ i, A i t
    · simp [ha]
    · obtain ⟨i,hi⟩ := not_forall.mp ha
      simpa [ha, hi] using (single_le_sum (f := fun j => if ¬ A j t then (1 : ℕ) else 0)
        (fun _ _ => Nat.zero_le _) (mem_univ i))
  rw [cnt_sum, cnt_sum]
  calc _ ≤ _ := sum_le_sum fun t _ => hp t
       _ = _ := sum_add_distrib
       _ ≤ _ := by
         apply Nat.add_le_add
         · exact sum_le_sum fun x _ => by split_ifs <;> omega
         · rw [sum_comm]
           calc _ ≤ ∑ _ : U, L := by
                    apply sum_le_sum; intro i _; apply le_trans _ (h i); rw [cnt_sum]
                    exact sum_le_sum fun t _ => by split_ifs <;> omega
                _ = _ := by simp

variable (G : SimpleGraph V)
def OK (x y : V) := x ≠ y ∧ co G x y = 1 ∧ ¬ G.Adj x y
def Bad (z : V × V) := ¬ OK G z.1 z.2
def Dirty (z : (V × V) × V) := Bad G z.1 ∧ G.Adj z.1.1 z.2 ∧ G.Adj z.1.2 z.2

@[simp] theorem in_nb {x y : V} : y ∈ nb G x ↔ G.Adj x y := by simp [nb]

theorem ok_symm {x y : V} (h : OK G x y) : OK G y x :=
  ⟨h.1.symm, by simpa [co, inter_comm] using h.2.1, fun a => h.2.2 a.symm⟩

variable [Nonempty V]
open Classical in
/-- This total choice is used only after a local uniqueness test passes. -/
def join (x y : V) : V :=
  if h : ∃ z, G.Adj x z ∧ G.Adj y z then h.choose else Classical.arbitrary V

theorem join_adj {x y : V} (h : OK G x y) : G.Adj x (join G x y) ∧ G.Adj y (join G x y) := by
  classical
  have hn := Finset.card_pos.mp (show 0 < (nb G x ∩ nb G y).card by rw [← co, h.2.1]; decide)
  have hex : ∃ z, G.Adj x z ∧ G.Adj y z := by simpa [Finset.Nonempty] using hn
  simpa [join, hex] using hex.choose_spec

omit [Nonempty V] in
theorem common_eq {x y z z' : V} (h : OK G x y) (hx : G.Adj x z) (hy : G.Adj y z)
    (hx' : G.Adj x z') (hy' : G.Adj y z') : z = z' := by
  classical
  exact (card_le_one_iff (s := nb G x ∩ nb G y)).mp h.2.1.le (by simp [hx,hy]) (by simp [hx',hy'])

/-- A uniform degree cap gives injective neighbourhood addresses. -/
structure Chart (D : ℕ) where
  ix : V → V → Fin D
  recover : ∀ {x y z}, G.Adj x y → G.Adj x z → ix x y = ix x z → y = z

omit [Nonempty V] in
theorem chart_of_cap {D : ℕ} (hD : 0 < D) (cap : ∀ x, (nb G x).card ≤ D) : Nonempty (Chart G D) := by
  classical
  have (x : V) : Nonempty ((nb G x) ↪ Fin D) := Function.Embedding.nonempty_of_card_le (by simpa only [Fintype.card_coe, Fintype.card_fin] using cap x)
  let f x := (this x).some
  let ix (x y : V) := if h : y ∈ nb G x then f x ⟨y,h⟩ else ⟨0,hD⟩
  refine ⟨⟨ix, ?_⟩⟩
  intro x y z hy hz he
  have := (f x).injective (by simpa only [ix, dif_pos ((in_nb _).mpr hy), dif_pos ((in_nb _).mpr hz)] using he : f x ⟨y,(in_nb _).mpr hy⟩ = f x ⟨z,(in_nb _).mpr hz⟩)
  exact congrArg Subtype.val this

end
end E713.Frame
