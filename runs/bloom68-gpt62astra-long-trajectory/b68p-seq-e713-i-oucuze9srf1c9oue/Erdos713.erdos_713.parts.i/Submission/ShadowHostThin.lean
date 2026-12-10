import Submission.ShadowHostPlace

/-! Six thin sides on independent entries. Choose the center as a function
of its own triple only. In an inter-star collision the other center lies at
distance at most one from one of the four first-star labels. This includes
coincident centers, crossed spokes and center/spoke coincidences. -/
namespace Shadow713.Host
open Finset Function LinearRemoval SimpleGraph Marked
noncomputable section
private def slots (i : Fin 6) : Finset (Fin 7) := {sideRows i 0,sideRows i 1,sideRows i 2}
private theorem mem_slots (i a) : a ∈ slots i ↔ ∃ j, sideRows i j = a := by simp [slots,Fin.exists_fin_succ,eq_comm]
private theorem new_slots : ∀ i j, i ≠ j → (slots j \ slots i).card = 2 := by decide
private theorem free_slots : ∀ i j, i ≠ j → (univ \ (slots i ∪ slots j)).card = 2 := by decide

open scoped Classical
set_option backward.isDefEq.respectTransparency false
variable {V : Type} [Fintype V] {G : SimpleGraph V} {p : V}

private def pick (t : Fin 3 → Point G p) := if h : (pool₃ t).Nonempty then h.choose else p

private theorem pick_mem {t : Fin 3 → Point G p} (h : tripleSet t ∈ (raw G p).blue) : pick t ∈ pool₃ t := by
  have hh : (pool₃ t).Nonempty := card_pos.mp (mem_filter.mp h).2.2.1
  simp [pick,hh,hh.choose_spec]

private def pkg (x : Fin 7 → Point G p) (i : Fin 6) := packet (x ∘ sideRows i) (pick (x ∘ sideRows i))
private def near (t : Fin 3 → Point G p) := univ.biUnion fun a : Packet ↦
  insert (packet t (pick t) a) (Support.nb G (packet t (pick t) a))
private theorem near_card {d : ℕ} (hd : ∀ v, deg G v ≤ d) (t : Fin 3 → Point G p) : (near t).card ≤ 4*(d+1) := by
  refine (card_biUnion_le_card_mul _ _ (d+1) ?_).trans_eq (by simp)
  intro a _; exact (card_insert_le ..).trans (Nat.add_le_add_right (hd _) _)

private def clash (G : SimpleGraph V) (p : V) (i j : Fin 6) := (blueCopies sideRows (raw G p).blue).filter fun x ↦
  ∃ a b, pkg x i a = pkg x j b

private theorem clash_cost (sqf : SquareFree G) {d : ℕ} (hd : ∀ v, deg G v ≤ d) {i j : Fin 6} (hne : i ≠ j) :
    (clash G p i j).card ≤ (Fintype.card (Point G p))^3 * (4*(d+1)*(d^2*(Fintype.card (Point G p))^2)) := by
  let z (x : Fin 7 → Point G p) := pick (x ∘ sideRows j)
  let Q := clash G p i j
  refine (two_keys (n := d^2*(Fintype.card (Point G p))^2) Q univ near (fun x ↦ x ∘ sideRows i) z ?_ (fun t _ ↦ near_card hd t) ?_).trans_eq (by simp)
  · intro x hx; obtain ⟨hx',a,b,he⟩ := mem_filter.mp hx
    refine ⟨mem_univ _,mem_biUnion.mpr ⟨a,mem_univ _,?_⟩⟩
    change z x ∈ insert (pkg x i a) (Support.nb G (pkg x i a)); rw [he]
    cases b with
    | none => exact mem_insert_self ..
    | some l => exact mem_insert_of_mem (Support.mem_nb.mpr (row_rod (pick_mem ((mem_blueCopies.mp hx').2 j)) l).2.symm)
  · intro t u
    let J := slots j \ slots i; let K := univ \ (slots i ∪ slots j)
    let key (x : Fin 7 → Point G p) := ((fun a : J ↦ x a.val),(fun a : K ↦ x a.val))
    refine (card_le_card_of_injOn (t := (Fintype.piFinset fun _ : J ↦ (raw G p).block u) ×ˢ (univ : Finset (K → Point G p))) key ?_ ?_).trans ?_
    · intro x hx; simp only [mem_coe,mem_filter] at hx
      have hc : x ∈ blueCopies sideRows (raw G p).blue := (mem_filter.mp hx.1).1
      have hz := pick_mem ((mem_blueCopies.mp hc).2 j)
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,mem_univ _⟩
      intro a; obtain ⟨l,hl⟩ := (mem_slots ..).mp (mem_sdiff.mp a.property).1
      exact hx.2.2 ▸ (hl ▸ on_row hz l : x a.val ∈ (raw G p).block (z x))
    · intro x hx y hy he; simp only [mem_coe,mem_filter] at hx hy
      have hi := hx.2.1.trans hy.2.1.symm
      funext a; by_cases h₁ : a ∈ slots i
      · obtain ⟨l,rfl⟩ := (mem_slots ..).mp h₁; exact congrFun hi l
      by_cases h₂ : a ∈ slots j
      · exact congrFun (congrArg Prod.fst he) (⟨a,mem_sdiff.mpr ⟨h₂,h₁⟩⟩ : J)
      · exact congrFun (congrArg Prod.snd he) (⟨a,by simp [K,h₁,h₂]⟩ : K)
    · simp only [card_product,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fun,Fintype.card_coe,J,K,new_slots i j hne,free_slots i j hne]
      gcongr; exact (block_cap sqf _).trans (hd _)

/-- Exceptional six-side arrays. With `|X| = O(k²)` and `d = O(k)` the
bound is `O(k^13)`; the entries are not required to lie on any common block. -/
def conflicts (G : SimpleGraph V) (p : V) := univ.biUnion fun ij : Fin 6 × Fin 6 ↦ if ij.1 ≠ ij.2 then clash G p ij.1 ij.2 else ∅

theorem conflicts_cost (sqf : SquareFree G) {d : ℕ} (hd : ∀ v, deg G v ≤ d) :
    (conflicts G p).card ≤ 36*((Fintype.card (Point G p))^3 * (4*(d+1)*(d^2*(Fintype.card (Point G p))^2))) := by
  unfold conflicts; refine (card_biUnion_le_card_mul _ _ ((Fintype.card (Point G p))^3 * (4*(d+1)*(d^2*(Fintype.card (Point G p))^2))) ?_).trans_eq (by simp)
  rintro ⟨i,j⟩ _; by_cases h : i = j
  · simp [h]
  · simp only [if_pos h]; exact clash_cost sqf hd h

theorem thin_place (sqf : SquareFree G) {x : Fin 7 → Point G p} (hx : x ∈ blueCopies sideRows (raw G p).blue)
    (hr : Injective (fun i ↦ spoke G p (x i))) (hn : ∀ i j, ¬ G.Adj (x i).val (x j).val)
    (hc : x ∉ conflicts G p) : Nonempty (OpenLift G (Subtype.val ∘ x)) := by
  have hi := (mem_blueCopies.mp hx).1
  have hz (i) := pick_mem ((mem_blueCopies.mp hx).2 i)
  refine assemble_sides (pkg x) (fun i ↦ ⟨_,hz i,rfl⟩) ((header_inj hi hr).sumElim ?_ ?_)
  · rintro ⟨i,a⟩ ⟨j,b⟩ he; by_cases d : i = j
    · subst j; exact Prod.ext rfl (packet_inj sqf (hi.comp (sideRows_linear.1 i)) (hz i) he)
    · apply False.elim; apply hc; apply mem_biUnion.mpr; refine ⟨(i,j),mem_univ _,?_⟩
      simp only [if_pos d]; exact mem_filter.mpr ⟨hx,a,b,he⟩
  · rintro a ⟨i,b⟩; exact head_apart hn i (hz i) a b

end
end Shadow713.Host
