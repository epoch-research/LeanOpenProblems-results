import Submission.E713.FanBudget

/-! # Two-path reach, with an equality remainder

A missing witness slot costs at least `1/81` in reciprocal reach. For an extra
witness outside the slots we count the *terminal* of a bad wedge, not all its
witnesses. Thus the mate cover handles even pairs of large codegree.
-/
namespace E713.Fan
open SimpleGraph Finset
open scoped Classical
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

noncomputable def outsideWedges (A : Finset V) := arcs G fun x a =>
  if x ∈ A then 0 else ((N G x).filter fun b => b ≠ a ∧ 2 ≤ w G a b).card

noncomputable def excess (A : Finset V) (L : ℕ) (x a : V) :=
  (N G x).filter fun b => ¬common G a b ⊆ slots G A L x a
noncomputable def mismatch (A : Finset V) (L : ℕ) (x a : V) :=
  (N G x).filter fun b => common G a b ≠ slots G A L x a

private theorem excess_marked {A : Finset V} {x a : V} (L : ℕ) (hf : FreeOn G A 9) (hx : x ∈ A) (e : G.Adj x a) :
    (excess G A L x a).card ≤ 17+16*L := by
  obtain ⟨H,hH,hit⟩ := mate_cover G e (hf (Or.inl hx))
  let C (y : V) := if w G x y < L then common G x y else ∅
  have sub : excess G A L x a ⊆ insert a (H ∪ H.biUnion C) := by
    intro b hb; obtain ⟨hb,hn⟩ := mem_filter.mp hb
    by_cases hba : b = a
    · simp [hba]
    obtain ⟨y,hy,hy'⟩ := not_subset.mp hn
    have hya := (mem_common.mp hy).1
    have hyb := (mem_common.mp hy).2
    have hyx : y ≠ x := fun he => hy' (he ▸ mem_insert_self ..)
    have hl : w G x y < L := lt_of_not_ge (fun h => hy' (mem_insert_of_mem ((mem_charges G).mpr ⟨hx,hya,hyx,h⟩)))
    have exb := (G.mem_neighborFinset _ _).mp hb
    rcases hit b y ⟨exb,hyb,hya.symm,hba,hyx⟩ with h|h
    · exact mem_insert_of_mem (mem_union_left _ h)
    · exact mem_insert_of_mem (mem_union_right _ (mem_biUnion.mpr ⟨y,h,by simpa [C,hl] using mem_common.mpr ⟨exb,hyb.symm⟩⟩))
  have hc (y : V) : (C y).card ≤ L := by dsimp [C]; split_ifs with h; exact h.le; simp
  have hc' : (H.biUnion C).card ≤ H.card * L := card_biUnion_le.trans (by simpa using sum_le_sum (s := H) (fun y _ => hc y))
  have h1 := card_le_card sub
  have h2 := card_insert_le a (H ∪ H.biUnion C)
  have h3 := card_union_le H (H.biUnion C)
  have := Nat.mul_le_mul_right L hH
  omega

/-- The exceptional count used for the localized reciprocal reach bound. -/
theorem excess_bound {A : Finset V} (L : ℕ) (hf : FreeOn G A 9) : arcs G (fun x a => (excess G A L x a).card) ≤
    (17+16*L)*volume G + outsideWedges G A := by
  let o (x a : V) := if x ∈ A then 0 else ((N G x).filter fun b => b ≠ a ∧ 2 ≤ w G a b).card
  have loc (x a : V) (e : G.Adj x a) : (excess G A L x a).card ≤ (17+16*L) + o x a := by
    by_cases hx : x ∈ A
    · simpa only [o,if_pos hx,add_zero] using excess_marked G L hf hx e
    let Z := (N G x).filter fun b => b ≠ a ∧ 2 ≤ w G a b
    have sub : excess G A L x a ⊆ insert a Z := by
      intro b hb; obtain ⟨hb,hn⟩ := mem_filter.mp hb
      by_cases hba : b = a
      · simp [hba]
      obtain ⟨y,hy,hy'⟩ := not_subset.mp hn
      have hyx : y ≠ x := fun he => hy' (he ▸ mem_insert_self ..)
      exact mem_insert_of_mem (mem_filter.mpr ⟨hb,hba,one_lt_card.mpr ⟨y,hy,x,mem_common.mpr ⟨e.symm,((G.mem_neighborFinset _ _).mp hb).symm⟩,hyx⟩⟩)
    have := (card_le_card sub).trans (card_insert_le _ _); simp only [o,if_neg hx]; change _ ≤ _ + Z.card; omega
  have h := arcs_mono G loc
  have c := arcs_const G (17+16*L)
  simpa only [arcs,sum_add_distrib,← c,outsideWedges,o] using h

noncomputable def reach (A : Finset V) (L : ℕ) : ℝ := arcs G fun x a => (G.degree x : ℝ)/T G A L x a

private theorem reciprocal_count : arcs G (fun x a => ∑ b ∈ N G x, 1/(w G a b : ℝ)) ≤ (Fintype.card V : ℝ)^2 := by
  unfold arcs
  rw [sum_comm' (t' := univ) (s' := N G) (fun x a => by simp [adj_comm])]
  calc
    _ = ∑ a : V, ∑ b : V, ∑ _ ∈ common G a b, 1/(w G a b : ℝ) := by
      congr 1; ext a; exact sum_comm' (fun x b => by simp [adj_comm])
    _ ≤ ∑ _ : V, ∑ _ : V, (1:ℝ) := by
      gcongr with a _ b _
      rw [sum_const,nsmul_eq_mul]; by_cases h : w G a b = 0
      · simp [show (common G a b).card = 0 from h]
      · rw [mul_one_div_cancel (by exact_mod_cast h : (w G a b : ℝ) ≠ 0)]
    _ = _ := by simp [sq]

private theorem reach_point {A : Finset V} {L : ℕ} (hf : FreeOn G A 9) (hl : 20 ≤ L) {x a b : V}
    (ha : G.Adj x a) (hb : G.Adj x b) :
    1/(T G A L x a : ℝ) + (if common G a b ≠ slots G A L x a then 1 else 0)/81 ≤
      1/(w G a b : ℝ) + 2*(if ¬common G a b ⊆ slots G A L x a then 1 else 0) := by
  let C := common G a b; let S := slots G A L x a
  change 1/(S.card : ℝ) + (if C ≠ S then 1 else 0)/81 ≤ 1/(C.card : ℝ) + 2*(if ¬C ⊆ S then 1 else 0)
  have hp : 0 < C.card := card_pos.mpr ⟨x,mem_common.mpr ⟨ha.symm,hb.symm⟩⟩
  have ht := T_pos G A L x a; change 0 < S.card at ht
  have h9 := T_le G hf hl ha; change S.card ≤ 9 at h9
  have htr : (1:ℝ) ≤ S.card := by exact_mod_cast ht
  have hcr : (0:ℝ) < C.card := by exact_mod_cast hp
  by_cases sub : C ⊆ S
  · rw [if_neg (not_not.mpr sub),mul_zero,add_zero]; by_cases eq : C = S
    · simp [eq]
    rw [if_pos eq]
    have lt := card_lt_card (ssubset_of_subset_of_ne sub eq)
    have gap : (C.card : ℝ)+1 ≤ S.card := by exact_mod_cast lt
    have top : (S.card : ℝ) ≤ 9 := by exact_mod_cast h9
    have top' : (C.card : ℝ) ≤ 9 := by linarith
    field_simp
    nlinarith only [mul_le_mul top top' (by positivity) (by norm_num),gap]
  · have le1 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) htr
    have nn : 0 ≤ 1/(C.card:ℝ) := by positivity
    split_ifs <;> linarith only [le1,nn]

/-- Reach and the integer equality remainder. This includes all `b`, even `a`
itself, among the neighbors in the mismatch count. -/
theorem reach_bound {A : Finset V} {L : ℕ} (hf : FreeOn G A 9) (hl : 20 ≤ L) :
    reach G A L + (arcs G (fun x a => (mismatch G A L x a).card) : ℝ)/81 ≤
    (Fintype.card V : ℝ)^2 + 2*((17+16*(L:ℝ))*volume G + outsideWedges G A) := by
  let m (x a : V) := (mismatch G A L x a).card
  let f (x a : V) := (excess G A L x a).card
  have loc (x a) (ha : G.Adj x a) : (G.degree x : ℝ)/T G A L x a + (m x a : ℝ)/81 ≤
      (∑ b ∈ N G x, 1/(w G a b : ℝ)) + 2*(f x a : ℝ) := by
    have h := sum_le_sum (s := N G x) fun b hb => reach_point G hf hl ha ((G.mem_neighborFinset _ _).mp hb)
    simpa only [sum_add_distrib,← sum_div,sum_const,card_neighborFinset_eq_degree,nsmul_eq_mul,mul_one,← mul_sum,sum_boole,m,mismatch,f,excess] using h
  have h := arcs_mono G loc
  have hrec := reciprocal_count G
  have exc : ((arcs G f : ℕ) : ℝ) ≤ (17+16*(L:ℝ))*volume G + outsideWedges G A := by exact_mod_cast excess_bound G L hf
  simp only [arcs,sum_add_distrib,← sum_div,← mul_sum,Nat.cast_sum] at h exc hrec
  simp only [arcs,reach,Nat.cast_sum]
  dsimp only [f,m] at h exc; linarith only [h,hrec,exc]

@[simp] theorem outsideWedges_univ : outsideWedges G univ = 0 := by simp [outsideWedges,arcs]
end E713.Fan
