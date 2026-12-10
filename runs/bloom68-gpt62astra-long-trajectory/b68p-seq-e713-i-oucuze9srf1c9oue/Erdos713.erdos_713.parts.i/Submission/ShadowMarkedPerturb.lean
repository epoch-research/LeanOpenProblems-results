import Submission.ShadowMarkedBoard

/-! Off the exceptional blue tuples, one *fixed* eligible center per blue
triple works. For an inter-packet conflict the second center lies at distance
at most one from the first packet. The two new Fano entries must then belong
to its small entry list. This includes center collisions and spoke conflicts
at different entry positions. -/
namespace Shadow713.Marked.Board
open Finset Function SimpleGraph LinearRemoval
noncomputable section

private def slots (i : Fin 7) : Finset (Fin 7) := {rows i 0,rows i 1,rows i 2}
private theorem mem_slots (i k : Fin 7) : k ∈ slots i ↔ ∃ a, rows i a = k := by simp [slots,Fin.exists_fin_succ,eq_comm]
private theorem two_new : ∀ i j, i ≠ j → (slots j \ slots i).card = 2 := by decide
private theorem two_free : ∀ i j, i ≠ j → (univ \ (slots i ∪ slots j)).card = 2 := by decide

open scoped Classical
set_option backward.isDefEq.respectTransparency false

variable {V X : Type*} [Fintype V] [Fintype X] {G : SimpleGraph V} {R : Finset (V × V)} (A : Board G R X)

private def pick (T : ℕ) (t : Fin 3 → X) : V := if h : (A.pool T (tripleSet t)).Nonempty then h.choose else A.o
private theorem pick_mem {T : ℕ} {t : Fin 3 → X} (h : tripleSet t ∈ A.blue T) : A.pick T t ∈ A.pool T (tripleSet t) := by
  have hh := (A.mem_blue.mp h).2.1; simp only [pick,dif_pos hh,hh.choose_spec]

private def pkg (T : ℕ) (x : Fin 7 → X) (i : Fin 7) := A.packet (x ∘ rows i) (A.pick T (x ∘ rows i))

private def radClash (i j : Fin 7) := univ.filter fun x : Fin 7 → X ↦ A.g (x i) = A.g (x j)

private theorem rad_cost {d : ℕ} (hd : ∀ v, deg G v ≤ d) {i j : Fin 7} (hne : i ≠ j) :
    (A.radClash i j).card ≤ (Fintype.card X)^6*d := by
  obtain ⟨v,hv⟩ := Fin.exists_succAbove_eq hne.symm
  refine (by_fibres _ univ (fun x : Fin 7 → X ↦ x ∘ i.succAbove) d (fun _ _ ↦ mem_univ _) ?_).trans_eq (by simp)
  intro t _; refine (card_le_card_of_injOn (t := nbr G (A.g (t v))) (fun x : Fin 7 → X ↦ A.e (x i)) ?_ ?_).trans (hd _)
  · intro x hx; simp only [mem_coe,mem_filter,radClash,mem_univ,true_and] at hx
    have he : x j = t v := hv ▸ congrFun hx.2 v
    exact (mem_nbr ..).mpr ((hx.1.trans (congrArg A.g he)) ▸ (A.ray _).1.symm)
  · intro x hx y hy he; funext k; rcases eq_or_ne k i with rfl|hk
    · exact A.e.injective he
    · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hk
      simp only [mem_coe,mem_filter] at hx hy; exact congrFun (hx.2.trans hy.2.symm) l

private def near (t : Fin 3 → X) (z : V) := univ.biUnion fun a : Packet ↦ insert (A.packet t z a) (nbr G (A.packet t z a))
omit [Fintype X] in
private theorem near_card {d : ℕ} (hd : ∀ v, deg G v ≤ d) (t : Fin 3 → X) (z : V) : (A.near t z).card ≤ 4*(d+1) := by
  refine (card_biUnion_le_card_mul _ _ (d+1) ?_).trans_eq (by simp)
  intro a _; exact (card_insert_le ..).trans (Nat.add_le_add_right (hd _) _)

private def interClash (T : ℕ) (i j : Fin 7) := (blueCopies rows (A.blue T)).filter fun x ↦ ∃ a b, A.pkg T x i a = A.pkg T x j b

private theorem inter_cost {d s T : ℕ} (hd : ∀ v, deg G v ≤ d) (hs : ∀ z, (A.S z).card ≤ s) {i j : Fin 7} (hne : i ≠ j) :
    (A.interClash T i j).card ≤ (Fintype.card X)^3 * (4*(d+1) * (s^2*(Fintype.card X)^2)) := by
  let z (x : Fin 7 → X) := A.pick T (x ∘ rows j)
  let Q := A.interClash T i j
  refine (two_keys (n := s^2*(Fintype.card X)^2) Q univ (fun t ↦ A.near t (A.pick T t)) (fun x ↦ x ∘ rows i) z ?_ (fun t _ ↦ A.near_card hd ..) ?_).trans_eq (by simp)
  · intro x hx; obtain ⟨hx,a,b,he⟩ := mem_filter.mp hx
    refine ⟨mem_univ _,mem_biUnion.mpr ⟨a,mem_univ _,?_⟩⟩
    change z x ∈ insert (A.pkg T x i a) (nbr G (A.pkg T x i a)); rw [he]
    cases b with
    | none => exact mem_insert_self ..
    | some l =>
      have hz := A.pick_mem ((mem_blueCopies.mp hx).2 j)
      exact mem_insert_of_mem ((mem_nbr ..).mpr (A.rod _ _ (A.entry_mem hz l)).2.1.symm)
  · intro t u
    let J := slots j \ slots i
    let K := univ \ (slots i ∪ slots j)
    let key (x : Fin 7 → X) := ((fun a : J ↦ x a.val),(fun a : K ↦ x a.val))
    refine (card_le_card_of_injOn (t := (Fintype.piFinset fun _ : J ↦ A.S u) ×ˢ (univ : Finset (K → X))) key ?_ ?_).trans ?_
    · intro x hx; simp only [mem_coe,mem_filter] at hx
      have hc : x ∈ blueCopies rows (A.blue T) := (mem_filter.mp hx.1).1
      have hz := A.pick_mem ((mem_blueCopies.mp hc).2 j)
      refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,mem_univ _⟩
      intro a; obtain ⟨l,hl⟩ := (mem_slots ..).mp (mem_sdiff.mp a.property).1
      exact hx.2.2 ▸ (hl ▸ A.entry_mem hz l : x a.val ∈ A.S (z x))
    · intro x hx y hy he; simp only [mem_coe,mem_filter] at hx hy
      have hi := hx.2.1.trans hy.2.1.symm
      funext a; by_cases h₁ : a ∈ slots i
      · obtain ⟨l,rfl⟩ := (mem_slots ..).mp h₁; exact congrFun hi l
      by_cases h₂ : a ∈ slots j
      · exact congrFun (congrArg Prod.fst he) (⟨a,mem_sdiff.mpr ⟨h₂,h₁⟩⟩ : J)
      · exact congrFun (congrArg Prod.snd he) (⟨a,by simp [K,h₁,h₂]⟩ : K)
    · simp only [card_product,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fun,Fintype.card_coe,J,K,two_new i j hne,two_free i j hne]
      gcongr; exact hs _

/-- An upper bound in the absence of the lift, on exactly the ordered
injective Fano copies counted by `LinearRemoval.fano_many`. -/
theorem blue_upper {d s T : ℕ} (hd : ∀ v, deg G v ≤ d) (hs : ∀ z, (A.S z).card ≤ s)
    (hno : ¬ ∃ f : ClosedLift G, (f.role 6,f.role 13) ∈ R) :
    (blueCopies rows (A.blue T)).card ≤ 49*((Fintype.card X)^6*d + (Fintype.card X)^3*(4*(d+1)*(s^2*(Fintype.card X)^2))) := by
  let Q (ij : Fin 7 × Fin 7) := if ij.1 ≠ ij.2 then A.radClash ij.1 ij.2 ∪ A.interClash T ij.1 ij.2 else ∅
  refine (by_cover _ univ Q ((Fintype.card X)^6*d + (Fintype.card X)^3*(4*(d+1)*(s^2*(Fintype.card X)^2))) ?_ ?_).trans_eq (by norm_num)
  · intro x hx; have hx' := (mem_blueCopies.mp hx).1; have hz (i) := A.pick_mem ((mem_blueCopies.mp hx).2 i)
    by_cases hg : Injective (A.g ∘ x)
    · by_contra! h
      have hd (i j) (he : i ≠ j) (a b) : A.pkg T x i a ≠ A.pkg T x j b := by
        intro e; apply h (i,j) (mem_univ _); simp only [Q,if_pos he]; exact mem_union_right _ (mem_filter.mpr ⟨hx,a,b,e⟩)
      apply hno; refine A.assemble_packets x (A.pkg T x) (fun i ↦ ⟨_,hz i,rfl⟩) ((A.head_inj hx' hg).sumElim ?_ ?_)
      · rintro ⟨i,a⟩ ⟨j,b⟩ e; by_cases he : i = j
        · subst j; exact Prod.ext rfl (A.packet_inj (hx'.comp (rows_linear.1 i)) (hz i) e)
        · exact (hd i j he a b e).elim
      · rintro a ⟨i,b⟩; exact A.head_packet (hz i) a b
    · obtain ⟨i,j,e,hij⟩ := not_injective_iff.mp hg
      refine ⟨(i,j),mem_univ _,?_⟩; simp only [Q,if_pos hij]; exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
  · rintro ⟨i,j⟩ _; by_cases h : i = j
    · simp [Q,h]
    · simp only [Q,if_pos h]; exact (card_union_le ..).trans (Nat.add_le_add (A.rad_cost hd h) (A.inter_cost hd hs h))

end
end Shadow713.Marked.Board
