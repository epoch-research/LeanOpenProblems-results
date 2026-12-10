import Submission.Erdos713.BoolCells

/-! Construct partial rectangular Latin data and bound the cost of forbidding coincidences. -/
namespace Erdos713.BoolNet
open scoped Classical
universe u
variable {X : Type u} [Fintype X] {Q : SimpleGraph X}

namespace Seed
abbrev Rows (s : Seed Q) := ↥(pencil Q s.v s.inf)
abbrev Cols (s : Seed Q) := ↥(pencil Q s.h s.inf)
abbrev Symbols (s : Seed Q) := ↥(pencil Q s.d s.inf)

def CleanCell (s : Seed Q) (p : X × X) := ∃ z t, Clean Q s p.1 p.2 z t
noncomputable def pt (s : Seed Q) (p : X × X) : X :=
  if h : s.CleanCell p then h.choose else s.v
noncomputable def symb (s : Seed Q) (p : X × X) : X :=
  if h : s.CleanCell p then h.choose_spec.choose else s.d

theorem pt_symb (s : Seed Q) (p : X × X) (h : s.CleanCell p) :
    Clean Q s p.1 p.2 (s.pt p) (s.symb p) := by
  simp only [pt, symb, dif_pos h]; exact h.choose_spec.choose_spec

def Present (s : Seed Q) (p : X × X) := s.CleanCell p ∧ Safe s p.1 p.2 (s.pt p) (s.symb p)
theorem Present.nice {s : Seed Q} {p : X × X} (h : s.Present p) :
    Nice s p.1 p.2 (s.pt p) (s.symb p) := ⟨s.pt_symb _ h.1,h.2⟩

noncomputable def label (s : Seed Q) [Nonempty s.Symbols] (p : X × X) : s.Symbols :=
  if h : s.CleanCell p then ⟨s.symb p, line_pencil (s.pt_symb p h).td⟩ else Classical.ofNonempty

theorem coe_label {s : Seed Q} [Nonempty s.Symbols] {p : X × X} (h : s.Present p) :
    (s.label p : X) = s.symb p := by simp only [label, dif_pos h.1]

noncomputable def asRect (s : Seed Q) [Nonempty s.Symbols] (hn : ¬HasStrongFailure Q) :
    RectLatin s.Rows s.Cols s.Symbols where
  val := fun i j => s.label (i,j)
  filled := fun i j => s.Present (i,j)
  row_inj := by
    intro i j k hj hk h
    have ht := congrArg Subtype.val h
    rw [coe_label hj, coe_label hk] at ht
    apply Subtype.ext
    exact clean_row_inj hj.nice.1 (ht.symm ▸ hk.nice.1)
  col_inj := by
    intro i j k hij hkj h
    have ht := congrArg Subtype.val h
    rw [coe_label hij, coe_label hkj] at ht
    apply Subtype.ext
    exact clean_col_inj hij.nice.1 (ht.symm ▸ hkj.nice.1)
  swap := by
    intro i i' j j' h00 h11 h01 h10 h
    by_cases hi : i = i'
    · subst i'; exact h.symm
    by_cases hj : j = j'
    · subst j'; exact h
    by_contra hne
    have ht := congrArg Subtype.val h
    rw [coe_label h00,coe_label h11] at ht
    have hne' : s.symb ((i:X),(j':X)) ≠ s.symb ((i':X),(j:X)) := by
      intro e; apply hne; apply Subtype.ext; rw [coe_label h01,coe_label h10,e]
    apply hn
    apply failure_of_nice_square (s := s) (r1 := (i:X)) (r2 := (i':X)) (c1 := (j':X)) (c2 := (j:X))
      (z21 := s.pt ((i':X),(j':X)))
      (fun e => hi (Subtype.ext e)) (fun e => hj (Subtype.ext e.symm)) hne'
      h01.nice h00.nice _ h10.nice
    rw [ht]; exact h11.nice


private theorem filter_map_bound {A B : Type*} {p : Finset A} {target : Finset B}
    {E : A → Prop} [DecidablePred E] {u : A → B} (Hmap : ∀ x ∈ p, E x → u x ∈ target)
    (Hinj : ∀ x ∈ p, ∀ y ∈ p, E x → E y → u x = u y → x = y) :
    (p.filter E).card ≤ target.card := by
  classical
  apply Finset.card_le_card_of_injOn u
  · intro x hx; obtain ⟨hxp,hxe⟩ := Finset.mem_filter.mp hx; exact Hmap x hxp hxe
  · intro x hx y hy eq
    obtain ⟨xp,xe⟩ := Finset.mem_filter.mp hx
    obtain ⟨yp,ye⟩ := Finset.mem_filter.mp hy
    exact Hinj x xp y yp xe ye eq

/-- A jointly injective test requires dropping only O(q) cells, not O(q²). -/
theorem absent_card (s : Seed Q) :
    let R := pencil Q s.v s.inf
    let C := pencil Q s.h s.inf
    let T := pencil Q s.d s.inf
    (((R.product C).filter fun p => ¬s.Present p).card) ≤
      (gaps Q s).card + 4 + 7 * R.card + 4 * C.card + T.card := by
  classical
  intro R C T
  let P := R.product C
  let D := s.directions
  let E := s.zone ∪ D
  let B1 := D.product C
  let B2 := R.product D
  let B3 := P.filter fun p => s.CleanCell p ∧ s.symb p ∈ D
  let B4 := P.filter fun p => s.CleanCell p ∧ s.pt p ∈ E
  have cover : (P.filter fun p => ¬s.Present p) ⊆ ((((gaps Q s ∪ B1) ∪ B2) ∪ B3) ∪ B4) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp,habs⟩
    have hrc := Finset.mem_product.mp hp
    by_cases hg : s.CleanCell p
    · by_cases h1 : p.1 ∈ D
      · simp [B1, h1, hrc]
      by_cases h2 : p.2 ∈ D
      · simp [B2, h2, hrc]
      by_cases h3 : s.symb p ∈ D
      · simp [B3, hp, hg,h3]
      have h4 : s.pt p ∈ E := by
        by_contra nh
        exact habs ⟨hg,h1,h2,h3,fun w => nh (Finset.mem_union_left _ w),
                                fun w => nh (Finset.mem_union_right _ w)⟩
      simp [B4,hp,hg,h4]
    · have : p ∈ gaps Q s := Finset.mem_filter.mpr ⟨hp,hg⟩
      simp [this]
  have cD : D.card ≤ 3 := by
    change (insert s.v (insert s.h {s.d}) : Finset X).card ≤ 3
    have v := Finset.card_insert_le s.v (insert s.h {s.d})
    have h := Finset.card_insert_le s.h {s.d}; simp only [Finset.card_singleton] at h
    omega
  have cB3 : B3.card ≤ R.card * D.card := by
    rw [← Finset.card_product]
    refine filter_map_bound (p := P) (target := R.product D) (E := fun p => s.CleanCell p ∧ s.symb p ∈ D) (u := fun p => (p.1,s.symb p)) ?_ ?_
    · intro p hp h; exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp).1,h.2⟩
    · intro p hp p' hp' h h' eq
      obtain ⟨a,b⟩ := p; obtain ⟨i,j⟩ := p'
      have h1 := congrArg Prod.fst eq; have h2 := congrArg Prod.snd eq
      dsimp at h1 h2; subst i
      apply congrArg (Prod.mk a)
      exact clean_row_inj (s.pt_symb _ h.1) (h2.symm ▸ s.pt_symb _ h'.1)
  have cB4 : B4.card ≤ E.card := by
    refine filter_map_bound (p := P) (target := E) (E := fun p => s.CleanCell p ∧ s.pt p ∈ E) (u := s.pt) ?_ ?_
    · intro p hp H; exact H.2
    · intro p hp p' hp' h h' eq
      exact clean_rc_of_same_z (s.pt_symb _ h.1) (eq.symm ▸ s.pt_symb _ h'.1)
  have cE : E.card ≤ 1+R.card+C.card+T.card+D.card := by
    have c := Finset.card_union_le s.zone D
    have c' := Finset.card_insert_le s.inf ((R ∪ C) ∪ T)
    have a := Finset.card_union_le R C
    have b := Finset.card_union_le (R ∪ C) T
    change ((insert s.inf ((R∪C)∪T))∪D).card ≤ _
    change ((insert s.inf ((R∪C)∪T))∪D).card ≤ (insert s.inf ((R∪C)∪T)).card+D.card at c
    omega
  have H0 := Finset.card_le_card cover
  have h1 := Finset.card_union_le (gaps Q s) B1
  have h2 := Finset.card_union_le (gaps Q s ∪ B1) B2
  have h3 := Finset.card_union_le ((gaps Q s ∪ B1)∪B2) B3
  have h4 := Finset.card_union_le (((gaps Q s ∪ B1)∪B2)∪B3) B4
  have b1 : B1.card ≤ 3*C.card := (Finset.card_product D C).le.trans (Nat.mul_le_mul_right _ cD)
  have b2 : B2.card ≤ 3*R.card := (Finset.card_product R D).le.trans (by rw [Nat.mul_comm]; gcongr)
  have b3 : B3.card ≤ 3*R.card := cB3.trans (by rw [Nat.mul_comm]; gcongr)
  change (P.filter fun p => ¬ s.Present p).card ≤ _
  omega

end Seed
end Erdos713.BoolNet
