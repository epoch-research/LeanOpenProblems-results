import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.EquivFin

/-! # Finite red batching before a second blue pass

Only the selected mask `E0 ⊆ E` is batched. The primitive certificate says **one**
palette contains the whole `E0`-row of each active donor. Different rows may reuse a
palette; different batches never reuse a row. No assumption is made on `E \ E0`.
The finsets of edges below are restrictions of `E0`, not complete rectangles.
-/

namespace Erdos1083.MixedBatch10

open Finset
open scoped Classical
noncomputable section

variable {X Y : Type*}


def donors (E0 : Finset (X × Y)) : Finset X := E0.image Prod.fst

lemma mem_donors {E0 : Finset (X × Y)} {e : X × Y} (he : e ∈ E0) : e.1 ∈ donors E0 :=
  mem_image_of_mem _ he


def RowLists (E0 : Finset (X × Y)) (F : Finset (Finset Y)) : Prop :=
  ∀ x ∈ donors E0, ∃ l ∈ F, ∀ y, (x, y) ∈ E0 → y ∈ l



structure Batches (E E0 : Finset (X × Y)) (F : Finset (Finset Y)) (slots cap U n : ℕ) where
  sub : E0 ⊆ E
  count : ℕ
  count_le : count ≤ slots
  S : Fin count → Finset X
  l : Fin count → Finset Y
  active : ∀ i, (S i).Nonempty
  red_sub : ∀ i, S i ⊆ donors E0
  red_le : ∀ i, (S i).card ≤ cap
  list_mem : ∀ i, l i ∈ F
  blue_load : ∀ i, U * (l i).card ≤ n
  disjoint : Pairwise fun i j => Disjoint (S i) (S j)
  cover : ∀ x ∈ donors E0, ∃ i, x ∈ S i
  contains : ∀ i (e : X × Y), e ∈ E0 → e.1 ∈ S i → e.2 ∈ l i

namespace Batches

variable {E E0 : Finset (X × Y)} {F : Finset (Finset Y)} {slots cap U n : ℕ}
variable (p : Batches E E0 F slots cap U n)


def edges (i : Fin p.count) : Finset (X × Y) := E0.filter (fun e => e.1 ∈ p.S i)

@[simp] theorem mem_edges (i : Fin p.count) (e : X × Y) :
    e ∈ p.edges i ↔ e ∈ E0 ∧ e.1 ∈ p.S i := mem_filter

theorem edges_sub (i : Fin p.count) : p.edges i ⊆ E0 := filter_subset ..

theorem eligible (i : Fin p.count) : p.edges i ⊆ E := (p.edges_sub i).trans p.sub

theorem ends (i : Fin p.count) : p.edges i ⊆ p.S i ×ˢ p.l i := by
  intro e he
  obtain ⟨he0,hx⟩ := (p.mem_edges i e).mp he
  exact mem_product.mpr ⟨hx, p.contains i e he0 hx⟩









































theorem red_load {N K : ℕ} (p : Batches E E0 F slots (N ⌈/⌉ K) U n) (h : K ≤ N)
    (i : Fin p.count) : K * (p.S i).card ≤ 2 * N := by
  have h₁ := Nat.mul_le_mul_left K (p.red_le i)
  change K * (p.S i).card ≤ K * ((N + K - 1) / K) at h₁
  exact (h₁.trans (Nat.mul_div_le ..)).trans (by omega)

end Batches


private def pos (s : Finset X) (x : X) : ℕ :=
  if h : x ∈ s then (s.equivFin ⟨x, h⟩).val else 0

private lemma pos_lt {s : Finset X} {x : X} (hx : x ∈ s) : pos s x < s.card := by
  simpa only [pos, dif_pos hx] using (s.equivFin ⟨x, hx⟩).isLt

private lemma pos_inj (s : Finset X) : (↑s : Set X).InjOn (pos s) := by
  intro x hx y hy h
  have h' : (s.equivFin ⟨x, hx⟩).val = (s.equivFin ⟨y, hy⟩).val := by
    simpa only [pos, dif_pos (show x ∈ s from hx), dif_pos (show y ∈ s from hy)] using h
  exact congrArg Subtype.val (s.equivFin.injective (Fin.ext h'))





theorem batches_for {E E0 : Finset (X × Y)} (hsub : E0 ⊆ E) (F : Finset (Finset Y))
    (g : X → Finset Y) (hg : ∀ x ∈ donors E0, g x ∈ F) (hrow : ∀ e ∈ E0, e.2 ∈ g e.1)
    {slots budget cap U n : ℕ} (hslots : F.card + budget ≤ slots)
    (hsize : (donors E0).card ≤ budget * cap) (hshort : ∀ l ∈ F, U * l.card ≤ n) :
    ∃ p : Batches E E0 F slots cap U n, ∀ i x, x ∈ p.S i → p.l i = g x := by
  classical
  let D := donors E0
  rcases D.eq_empty_or_nonempty with hD | hD
  · refine ⟨{ sub := hsub, count := 0, count_le := Nat.zero_le _,
              S := Fin.elim0, l := Fin.elim0, active := fun i => i.elim0, red_sub := fun i => i.elim0,
              red_le := fun i => i.elim0, list_mem := fun i => i.elim0, blue_load := fun i => i.elim0,
              disjoint := fun {i} => i.elim0, contains := fun i => i.elim0,
              cover := fun x hx => (notMem_empty x (hD ▸ hx)).elim }, fun i => i.elim0⟩
  have hk : 0 < cap := Nat.pos_of_mul_pos_left ((card_pos.mpr hD).trans_le hsize)
  let fiber (l : Finset Y) := D.filter (fun x => g x = l)
  let key (x : X) := (g x, pos (fiber (g x)) x / cap)
  let keys := D.image key
  have own (x : X) (hx : x ∈ D) : x ∈ fiber (g x) := mem_filter.mpr ⟨hx, rfl⟩
  have hcount : keys.card ≤ slots := by
    let possible (l : Finset Y) := (range ((fiber l).card / cap + 1)).image (Prod.mk l)
    have sub : keys ⊆ F.biUnion possible := by
      intro j hj
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hj
      refine mem_biUnion.mpr ⟨g x, hg x hx, mem_image.mpr ⟨_, mem_range.mpr ?_, rfl⟩⟩
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (pos_lt (own x hx)).le)
    have hsum : ∑ l ∈ F, (fiber l).card = D.card :=
      (card_eq_sum_card_fiberwise (s := D) (t := F) (f := g) hg).symm
    have hquot : ∑ l ∈ F, (fiber l).card / cap ≤ budget := by
      apply Nat.le_of_mul_le_mul_left (c := cap) _ hk
      rw [mul_sum, Nat.mul_comm cap budget]
      exact (sum_le_sum fun l _ => Nat.mul_div_le (fiber l).card cap).trans (hsum ▸ hsize)
    calc
      keys.card ≤ (F.biUnion possible).card := card_le_card sub
      _ ≤ ∑ l ∈ F, (possible l).card := card_biUnion_le
      _ ≤ ∑ l ∈ F, ((fiber l).card / cap + 1) :=
        sum_le_sum fun l _ => card_image_le.trans (card_range _).le
      _ = (∑ l ∈ F, (fiber l).card / cap) + F.card := by simp [sum_add_distrib]
      _ ≤ slots := by omega
  let idx := keys.equivFin.symm
  let S (i : Fin keys.card) := D.filter (fun x => key x = (idx i).val)
  have hgS (i) {x : X} (hx : x ∈ S i) : g x = (idx i).val.1 :=
    congrArg Prod.fst (mem_filter.mp hx).2
  have hcap (i) : (S i).card ≤ cap := by
    let l := (idx i).val.1
    let r := pos (fiber l)
    have hr {x : X} (hx : x ∈ S i) : r x / cap = (idx i).val.2 := by
      have h := congrArg Prod.snd (mem_filter.mp hx).2
      change pos (fiber (g x)) x / cap = _ at h
      rwa [hgS i hx] at h
    have hf {x : X} (hx : x ∈ S i) : x ∈ fiber l := mem_filter.mpr ⟨(mem_filter.mp hx).1, hgS i hx⟩
    refine (card_le_card_of_injOn (t := range cap) (fun x => r x % cap)
      (fun x _ => mem_range.mpr (Nat.mod_lt _ hk)) ?_).trans (card_range _).le
    intro x hx y hy hxy
    change r x % cap = r y % cap at hxy
    apply pos_inj _ (hf hx) (hf hy)
    change r x = r y
    rw [← Nat.mod_add_div (r x) cap, ← Nat.mod_add_div (r y) cap, hxy, hr hx, hr hy]
  have active (i) : (S i).Nonempty := by
    obtain ⟨x, hx, hkey⟩ := mem_image.mp (idx i).prop
    exact ⟨x, mem_filter.mpr ⟨hx, hkey⟩⟩
  have hlist (i) : (idx i).val.1 ∈ F := by
    obtain ⟨x, hx⟩ := active i
    exact hgS i hx ▸ hg x (mem_filter.mp hx).1
  refine ⟨{ sub := hsub, count := keys.card, count_le := hcount, S := S,
            l := fun i => (idx i).val.1, active := active, red_sub := fun _ => filter_subset ..,
            red_le := hcap, list_mem := hlist, blue_load := fun i => hshort _ (hlist i),
            disjoint := ?_, cover := ?_, contains := fun i e he hx => hgS i hx ▸ hrow e he },
          fun i _ hx => (hgS i hx).symm⟩
  · intro i j hij
    exact disjoint_left.mpr fun _ hi hj => hij (idx.injective (Subtype.ext
      ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)))
  · intro x hx
    let j : keys := ⟨key x, mem_image_of_mem key hx⟩
    exact ⟨keys.equivFin j, mem_filter.mpr ⟨hx, congrArg Subtype.val (keys.equivFin.symm_apply_apply j).symm⟩⟩



theorem exists_batches {E E0 : Finset (X × Y)} (hsub : E0 ⊆ E) (F : Finset (Finset Y))
    {R A U H C n : ℕ} (hU : 1 ≤ U) (hroot : (donors E0).card ≤ R^A)
    (hF : F.card ≤ C * U^H) (hshort : ∀ l ∈ F, U * l.card ≤ n) (hrows : RowLists E0 F) :
    Nonempty (Batches E E0 F ((C+1)*U^H) (R^A ⌈/⌉ U^H) U n) := by
  classical
  let g (x : X) := if h : x ∈ donors E0 then (hrows x h).choose else ∅
  have hg (x) (hx : x ∈ donors E0) : g x ∈ F := by simpa [g, hx] using (hrows x hx).choose_spec.1
  have hr (e : X × Y) (he : e ∈ E0) : e.2 ∈ g e.1 := by
    have hx := mem_donors he
    simpa [g, hx] using (hrows e.1 hx).choose_spec.2 e.2 he
  have hd : 0 < U^H := Nat.pow_pos hU
  have hc : R^A ≤ U^H * (R^A ⌈/⌉ U^H) := (ceilDiv_le_iff_le_mul hd).mp le_rfl
  obtain ⟨p, _⟩ := batches_for hsub F g hg hr (slots := (C+1)*U^H)
    (by simpa [Nat.add_mul] using Nat.add_le_add_right hF (U^H)) (hroot.trans hc) hshort
  exact ⟨p⟩










end
end Erdos1083.MixedBatch10
