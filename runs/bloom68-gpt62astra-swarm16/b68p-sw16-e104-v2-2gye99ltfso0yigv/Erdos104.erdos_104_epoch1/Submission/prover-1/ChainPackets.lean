import Mathlib
set_option autoImplicit false
namespace Erdos104.ChainPackets
open Finset
structure Data (E R : Type*) (n : ℕ) where
  marks : Finset E
  rows : Finset R
  row : E → R
  b : E → ℕ
  c : E → ℕ
  row_mem : ∀ e ∈ marks, row e ∈ rows
  ranks : ∀ e ∈ marks, b e < n ∧ c e < n
  chain : ∀ e ∈ marks, ∀ f ∈ marks, row e = row f → e ≠ f →
    (b e < b f ∧ c e < c f) ∨ (b f < b e ∧ c f < c e)
namespace Data
variable {E R : Type*} {n : ℕ} (D : Data E R n)
def key (L : ℕ) (e : E) : R × ℕ := (D.row e, D.b e / L + D.c e / L)
noncomputable def cell (L : ℕ) (key : R × ℕ) : Finset E := by
  classical exact D.marks.filter fun e => D.key L e = key
@[simp] theorem mem_cell {L : ℕ} {s : R × ℕ} {e : E} :
    e ∈ D.cell L s ↔ e ∈ D.marks ∧ D.key L e = s := by classical simp [cell]
def keys (L : ℕ) := D.rows ×ˢ range (2 * (n / L) + 1)
theorem key_mem {L : ℕ} {e : E} (he : e ∈ D.marks) : D.key L e ∈ D.keys L := by
  have hb := Nat.div_le_div_right (D.ranks e he).1.le (c := L)
  have hc := Nat.div_le_div_right (D.ranks e he).2.le (c := L)
  exact mem_product.mpr ⟨D.row_mem e he, mem_range.mpr (by dsimp [key]; omega)⟩
theorem bins_eq {L : ℕ} {e f : E} (he : e ∈ D.marks) (hf : f ∈ D.marks)
    (hkey : D.key L e = D.key L f) :
    D.b e / L = D.b f / L ∧ D.c e / L = D.c f / L := by
  have h := congrArg Prod.snd hkey
  change D.b e / L + D.c e / L = D.b f / L + D.c f / L at h
  by_cases h' : e = f
  · simp [h']
  rcases D.chain e he f hf (congrArg Prod.fst hkey) h' with h'|h' <;>
    have hb := Nat.div_le_div_right h'.1.le (c := L) <;>
    have hc := Nat.div_le_div_right h'.2.le (c := L) <;> omega
noncomputable def good (L k : ℕ) : Finset E :=
  D.marks.filter fun e => k < (D.cell L (D.key L e)).card
@[simp] theorem mem_good {L k : ℕ} {e : E} : e ∈ D.good L k ↔
    e ∈ D.marks ∧ k < (D.cell L (D.key L e)).card := by simp [good]
theorem loss (L k : ℕ) : D.marks.card ≤ k * D.rows.card * (2*(n/L)+1) + (D.good L k).card := by
  classical
  let bad := D.marks \ D.good L k
  have hkey : ∀ e ∈ bad, D.key L e ∈ D.keys L := fun e he => D.key_mem (mem_sdiff.mp he).1
  have hb : bad.card = ∑ s ∈ D.keys L, (bad.filter fun e => D.key L e = s).card :=
    card_eq_sum_card_fiberwise hkey
  have bound (s : R × ℕ) : (bad.filter fun e => D.key L e = s).card ≤ k := by
    by_cases hs : (bad.filter fun e => D.key L e = s).Nonempty
    · obtain ⟨e,he⟩ := hs
      obtain ⟨hb',heq⟩ := mem_filter.mp he
      obtain ⟨hm, hn⟩ := mem_sdiff.mp hb'
      have hsk : (D.cell L s).card ≤ k := by
        by_contra! hgt
        exact hn (D.mem_good.mpr ⟨hm, heq ▸ hgt⟩)
      refine (card_le_card (t := D.cell L s) ?_).trans hsk
      intro x hx
      obtain ⟨hb'',heq'⟩ := mem_filter.mp hx
      exact D.mem_cell.mpr ⟨(mem_sdiff.mp hb'').1,heq'⟩
    · simp [not_nonempty_iff_eq_empty.mp hs]
  have hbad : bad.card ≤ k * D.rows.card * (2*(n/L)+1) := by
    calc
      bad.card = _ := hb
      _ ≤ ∑ _s ∈ D.keys L, k := sum_le_sum (fun s _ => bound s)
      _ = _ := by simp [keys]; ring
  have sub : D.good L k ⊆ D.marks := fun _ he => (D.mem_good.mp he).1
  have hsplit : bad.card + (D.good L k).card = D.marks.card := card_sdiff_add_card_eq_card sub
  rw [← hsplit]; exact Nat.add_le_add_right hbad _
structure Packet (L k : ℕ) (e : E) where
  slot : Fin (k+1) → E
  start : slot 0 = e
  inj : Function.Injective slot
  vertices : ∀ i, slot i ∈ D.cell L (D.key L e)
theorem packet_exists {L k : ℕ} {e : E} (he : e ∈ D.good L k) : Nonempty (D.Packet L k e) := by
  classical
  obtain ⟨hm,hk⟩ := D.mem_good.mp he
  let S := D.cell L (D.key L e)
  have heS : e ∈ S := D.mem_cell.mpr ⟨hm,rfl⟩
  have hh : Fintype.card (Fin k) ≤ Fintype.card (S.erase e) := by
    simp only [Fintype.card_fin, Fintype.card_coe, card_erase_of_mem heS]
    change k < S.card at hk
    omega
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le hh
  let f : Fin (k+1) → E := Fin.cases e (fun i => (g i).val)
  refine ⟨⟨f,rfl,?_,?_⟩⟩
  · intro i j
    refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
    · simp
    · intro h
      exact False.elim ((mem_erase.mp (g j').property).1 h.symm)
    · intro h
      exact False.elim ((mem_erase.mp (g i').property).1 h)
    · intro h
      exact congrArg Fin.succ (g.injective (Subtype.ext h))
  · exact Fin.cases heS (fun i => (mem_erase.mp (g i).property).2)
abbrev Code (L k : ℕ) := (Fin (k+1) → Fin L) × (Fin (k+1) → Fin L)
def Packet.code {D : Data E R n} {L k : ℕ} {e : E} (p : D.Packet L k e) (hL : 0 < L) : Code L k :=
  (fun i => ⟨D.b (p.slot i) % L, Nat.mod_lt _ hL⟩,
   fun i => ⟨D.c (p.slot i) % L, Nat.mod_lt _ hL⟩)
theorem Packet.decode {D : Data E R n} {L k : ℕ} {e : E} (p : D.Packet L k e) (hL : 0 < L) (i : Fin (k+1)) :
    D.b (p.slot i) = L * (D.b e / L) + ((p.code hL).1 i).val ∧
    D.c (p.slot i) = L * (D.c e / L) + ((p.code hL).2 i).val := by
  obtain ⟨hi, hk⟩ := D.mem_cell.mp (p.vertices i)
  have he := (D.mem_cell.mp (p.vertices 0)).1
  rw [p.start] at he
  obtain ⟨hb,hc⟩ := D.bins_eq hi he hk
  constructor
  · rw [← hb]; exact (Nat.div_add_mod _ _).symm
  · rw [← hc]; exact (Nat.div_add_mod _ _).symm
theorem Packet.ranks_injective {D : Data E R n} {L k : ℕ} {e : E} (p : D.Packet L k e) :
    Function.Injective (D.b ∘ p.slot) ∧ Function.Injective (D.c ∘ p.slot) := by
  have h (i j : Fin (k+1)) (hij : i ≠ j) := D.chain _ (D.mem_cell.mp (p.vertices i)).1
    _ (D.mem_cell.mp (p.vertices j)).1
    (congrArg Prod.fst ((D.mem_cell.mp (p.vertices i)).2.trans (D.mem_cell.mp (p.vertices j)).2.symm))
    (p.inj.ne hij)
  constructor <;> intro i j he <;> by_contra hn <;> rcases h i j hn with hh|hh <;>
    simp only [Function.comp_apply] at he <;> omega
theorem extract (L k : ℕ) (hL : 0 < L) :
    ∃ (S : Finset E) (code : Code L k),
      S ⊆ D.marks ∧
      D.marks.card ≤ k*D.rows.card*(2*(n/L)+1) + L^(2*(k+1))*S.card ∧
      ∀ e ∈ S, ∃ p : D.Packet L k e, p.code hL = code := by
  classical
  let G := D.good L k
  let P (e : G) : D.Packet L k e.val := Classical.choice (D.packet_exists e.property)
  let codeOf (e : G) := (P e).code hL
  let _ : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  let F (v : Code L k) := (univ : Finset G).filter (fun e => codeOf e = v)
  obtain ⟨v,_,hv⟩ := exists_max_image (univ : Finset (Code L k)) (fun v => (F v).card) univ_nonempty
  let S := (F v).map (Function.Embedding.subtype _)
  have hc : (F v).card = S.card := (card_map ..).symm
  have h : G.card ≤ L^(2*(k+1)) * S.card := by
    calc
      G.card = (univ : Finset G).card := by simp
      _ = ∑ v : Code L k, (F v).card := card_eq_sum_card_fiberwise (f := codeOf) (fun _ _ => mem_univ _)
      _ ≤ ∑ _v : Code L k, (F v).card := sum_le_sum hv
      _ = _ := by simp [hc,Code, Fintype.card_prod, two_mul, pow_add]
  refine ⟨S,v,?_,(D.loss L k).trans (Nat.add_le_add_left h _),?_⟩
  · intro e he
    obtain ⟨x,_,rfl⟩ := mem_map.mp he
    exact (D.mem_good.mp x.property).1
  · intro e he
    obtain ⟨x,hx,rfl⟩ := mem_map.mp he
    exact ⟨P x,(mem_filter.mp hx).2⟩
end Data
end Erdos104.ChainPackets
