import Submission.Proof.Work.MarkerCutContracts10

/-!
.                                               

                                                                                             
                                                                                          
                                                                                           
                                                                                           
            
-/

namespace Erdos1083.MixedLocal20

open MarkerCut10 MvPolynomial Finset

/-- .                                                                           
                                                             -/
structure Packets {H : ℕ} (C d b : ℕ) {α β : Type} (X : Finset α) (Y : Finset β)
    (E : Finset (α × β)) (loc : β → Point H) where
  P : Poly H
  ns : ℕ
  xs : Fin ns → Finset α
  ys : Fin ns → Finset β
  es : Fin ns → Finset (α × β)
  nonzero : P ≠ 0
  degree_le : P.totalDegree ≤ d * 2^b
  ns_le : ns ≤ 2*C*(2^b)^H
  xs_sub : ∀ j, xs j ⊆ X
  ys_sub : ∀ j, ys j ⊆ Y
  es_sub : ∀ j, es j ⊆ E
  es_product : ∀ j, es j ⊆ xs j ×ˢ ys j
  red_load : ∀ j, 2^b * (xs j).card ≤ X.card + 2^b
  blue_load : ∀ j, (2^b)^H * (ys j).card ≤ Y.card
  strict : ∀ j, ∀ y ∈ ys j, eval (loc y) P ≠ 0
  cover : ∀ e ∈ E, eval (loc e.2) P = 0 ∨ ∃ j, e ∈ es j
  unique : ∀ i j e, e ∈ es i → e ∈ es j → i = j

/-- .                                                                             
                                                                                        -/
private theorem split_rows {α : Type} (s : Finset α) {k : ℕ} (hk : 0 < k) :
    ∃ rows : Fin (s.card / k + 1) → Finset α,
      (∀ i, rows i ⊆ s ∧ (rows i).card ≤ k) ∧ (∀ x ∈ s, ∃! i, x ∈ rows i) := by
  classical
  let num (x : α) : ℕ := if h : x ∈ s then (s.equivFin ⟨x,h⟩).val else 0
  let rows (i : Fin (s.card / k + 1)) := s.filter (fun x => num x / k = i.val)
  refine ⟨rows, ?_, ?_⟩
  · intro i
    refine ⟨filter_subset _ _, ?_⟩
    calc (rows i).card ≤ (range k).card := by
           apply card_le_card_of_injOn (fun x => num x % k)
           · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ hk)
           · intro x hx y hy hxy
             obtain ⟨hx,hix⟩ := mem_filter.mp hx
             obtain ⟨hy,hiy⟩ := mem_filter.mp hy
             change num x % k = num y % k at hxy
             have hn : num x = num y := calc
               num x = num x % k + k * (num x / k) := (Nat.mod_add_div ..).symm
               _ = num y % k + k * (num y / k) := by rw [hxy, hix, hiy]
               _ = _ := Nat.mod_add_div ..
             exact congrArg Subtype.val (s.equivFin.injective (Fin.ext (by simpa [num,hx,hy] using hn)))
         _ = k := card_range k
  · intro x hx
    have h : num x < s.card := by simp [num,hx]
    refine ⟨⟨num x / k, Nat.lt_succ_of_le (Nat.div_le_div_right h.le)⟩, mem_filter.mpr ⟨hx,rfl⟩, ?_⟩
    intro j hj
    exact Fin.ext (mem_filter.mp hj).2.symm

/-- .                                                                  
                                                                                           
                                                                                       -/
theorem exists_packets {H C d : ℕ} (cut : CutFamily.{0} H C d) (hH : 1 ≤ H) (hC : 1 ≤ C)
    (b : ℕ) {α β : Type} (X : Finset α) (Y : Finset β) (E : Finset (α × β))
    (hE : E ⊆ X ×ˢ Y) (loc : β → Point H) (p : α → Poly H)
    (hp : ∀ x ∈ X, p x ≠ 0 ∧ (p x).totalDegree ≤ 2)
    (hEq : ∀ e ∈ E, eval (loc e.2) (p e.1) = 0) : Nonempty (Packets C d b X Y E loc) := by
  classical
  obtain ⟨m⟩ := cut b Y loc
  let V : ℕ := 2^b
  have hV : 0 < V := Nat.one_le_two_pow
  let k := X.card / V + 1
  have hk : 0 < k := Nat.succ_pos _
  have hXk : X.card < V*k := Nat.lt_mul_div_succ X.card hV
  have hkX : V*k ≤ X.card + V := by
    rw [show V*k = V*(X.card/V) + V by simp [k, Nat.mul_add]]
    exact Nat.add_le_add_right (Nat.mul_div_le X.card V) V
  let R (c : Set (Point H)) := X.filter (fun x => Hits (p x) c)
  have hits : (∑ c ∈ m.I, (R c).card) ≤ X.card * (C*V^(H-1)) := calc
    _ = ∑ x ∈ X, (m.I.filter (Hits (p x))).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := X) (t := m.I)
        (fun x c => Hits (p x) c)).symm
    _ ≤ ∑ _x ∈ X, C*V^(H-1) := sum_le_sum fun x hx => m.hits_le (p x) (hp x hx).1 (hp x hx).2
    _ = _ := sum_const_nat (fun _ _ => rfl)
  have hpow : V^(H-1)*V = V^H := by rw [← pow_succ, Nat.sub_add_cancel hH]
  have batches : (∑ c ∈ m.I, (R c).card/k) < C*V^H := by
    apply Nat.lt_of_mul_lt_mul_right (a := k)
    calc (∑ c ∈ m.I, (R c).card/k)*k = ∑ c ∈ m.I, (R c).card/k*k := sum_mul ..
         _ ≤ ∑ c ∈ m.I, (R c).card := sum_le_sum fun _ _ => Nat.div_mul_le_self ..
         _ ≤ X.card * (C*V^(H-1)) := hits
         _ < (V*k) * (C*V^(H-1)) := Nat.mul_lt_mul_of_pos_right hXk (Nat.mul_pos hC (Nat.pow_pos hV))
         _ = (C*V^H)*k := by rw [← hpow]; ring
  choose part part_bound part_cover using fun c : Set (Point H) => split_rows (R c) hk
  let J := (c : ↥m.I) × Fin ((R c).card / k + 1)
  have fan : Fintype.card J ≤ 2*C*V^H := calc
    _ = ∑ c ∈ m.I, ((R c).card/k + 1) := by
      simp only [J, Fintype.card_sigma, Fintype.card_fin]
      exact sum_coe_sort m.I (fun c => (R c).card / k + 1)
    _ = (∑ c ∈ m.I, (R c).card/k) + m.I.card := by simp [sum_add_distrib]
    _ ≤ C*V^H + C*V^H := Nat.add_le_add batches.le m.card_le
    _ = _ := by ring
  let red (i : J) := part i.1 i.2
  let blue (i : J) := Y.filter (fun y => loc y ∈ (i.1 : Set (Point H)))
  let edges (i : J) := E.filter (fun e => e ∈ red i ×ˢ blue i)
  have only_one (a b' : J) (e : α × β) (ha : e ∈ edges a) (hb : e ∈ edges b') : a = b' := by
    obtain ⟨ca,i⟩ := a
    obtain ⟨cb,j⟩ := b'
    obtain ⟨hri,hbi⟩ := mem_product.mp (mem_filter.mp ha).2
    obtain ⟨hrj,hbj⟩ := mem_product.mp (mem_filter.mp hb).2
    have hcell : ca = cb := Subtype.ext <|
      ((m.cell_spec ca.property).2.2.2 _ (mem_filter.mp hbi).2).symm.trans
        ((m.cell_spec cb.property).2.2.2 _ (mem_filter.mp hbj).2)
    subst cb
    obtain ⟨i₀,_,hu⟩ := part_cover ca e.1 ((part_bound ca i).1 hri)
    have hij : i = j := (hu i hri).trans (hu j hrj).symm
    subst j
    rfl
  let f : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
  refine ⟨{ P := m.P, ns := Fintype.card J, xs := red ∘ f, ys := blue ∘ f, es := edges ∘ f
            nonzero := m.nonzero, degree_le := m.degree_le, ns_le := fan
            xs_sub := fun j _ hx => (mem_filter.mp ((part_bound (f j).1 (f j).2).1 hx)).1
            ys_sub := fun _ => filter_subset _ _, es_sub := fun _ => filter_subset _ _
            es_product := fun _ _ he => (mem_filter.mp he).2
            red_load := fun j => (Nat.mul_le_mul_left V (part_bound (f j).1 (f j).2).2).trans hkX
            blue_load := fun j => m.load_le _ (f j).1.property
            strict := fun j _ hy => (m.cell_spec (f j).1.property).2.2.1 (mem_filter.mp hy).2
            cover := ?_
            unique := fun _ _ e h₁ h₂ => f.injective (only_one _ _ e h₁ h₂) }⟩
  intro e he
  by_cases h : eval (loc e.2) m.P = 0
  · exact Or.inl h
  right
  obtain ⟨hx,hy⟩ := mem_product.mp (hE he)
  let c := cell m.P (loc e.2)
  obtain ⟨hc,hcy⟩ := m.strict_cell hy h
  have hr : e.1 ∈ R c := mem_filter.mpr ⟨hx, ⟨loc e.2, hcy, hEq e he⟩⟩
  obtain ⟨j,hj,_⟩ := part_cover c e.1 hr
  let i : J := ⟨⟨c,hc⟩,j⟩
  refine ⟨f.symm i, ?_⟩
  change e ∈ edges (f (f.symm i))
  rw [f.apply_symm_apply]
  exact mem_filter.mpr ⟨he, mem_product.mpr ⟨hj, mem_filter.mpr ⟨hy,hcy⟩⟩⟩

end Erdos1083.MixedLocal20
