import Submission.GraphCore

/-! Arithmetic colorings of a square grid with its additional corner edge. -/

namespace Erdos74Proof

private theorem cycleAdj_symm' {D : ℕ} {a b : ℤ}
    (h : CycleAdj D a b) : CycleAdj D b a := by
  unfold CycleAdj at *
  tauto

private theorem even_int_mod_two {D : ℕ} (hD : Even D) : (D : ℤ) % 2 = 0 := by
  rcases hD with ⟨k, hk⟩
  omega

/-- Follow the path to `D`, and then alternate between the endpoints. -/
private def squareRamp (D : ℕ) (t : ℤ) : ℤ :=
  if t ≤ D then t else if t % 2 = 0 then D else 0

private theorem squareRamp_range (D : ℕ) {t : ℤ} (ht : 0 ≤ t) :
    0 ≤ squareRamp D t ∧ squareRamp D t ≤ D := by
  unfold squareRamp
  split_ifs <;> omega

private theorem squareRamp_step (D : ℕ) (hEven : (D : ℤ) % 2 = 0) (t : ℤ) :
    CycleAdj D (squareRamp D t) (squareRamp D (t + 1)) := by
  unfold squareRamp CycleAdj
  split_ifs <;> omega

private theorem squareRamp_adj (D : ℕ) (hEven : (D : ℤ) % 2 = 0)
    {a b : ℤ} (hab : a + 1 = b ∨ b + 1 = a) :
    CycleAdj D (squareRamp D a) (squareRamp D b) := by
  rcases hab with hab | hab
  · subst b
    exact squareRamp_step D hEven a
  · subst a
    exact cycleAdj_symm' (squareRamp_step D hEven b)

private theorem cycle_mod_range (D : ℕ) (a : ℤ) :
    0 ≤ a % ((D : ℤ) + 1) ∧ a % ((D : ℤ) + 1) ≤ D := by
  have hp : 0 < (D : ℤ) + 1 := by omega
  have h0 := Int.emod_nonneg a (ne_of_gt hp)
  have hlt := Int.emod_lt_of_pos a hp
  omega

private theorem cycle_mod_step (D : ℕ) (hD : 2 ≤ D) (a : ℤ) :
    CycleAdj D (a % ((D : ℤ) + 1)) ((a + 1) % ((D : ℤ) + 1)) := by
  have h1 : (1 : ℤ) % ((D : ℤ) + 1) = 1 :=
    Int.emod_eq_of_lt (by omega) (by omega)
  have ha := cycle_mod_range D a
  have hadd : (a + 1) % ((D : ℤ) + 1) =
      (a % ((D : ℤ) + 1) + 1) % ((D : ℤ) + 1) := by
    rw [Int.add_emod, h1]
  by_cases hlt : a % ((D : ℤ) + 1) < D
  · have hsmall : (a % ((D : ℤ) + 1) + 1) % ((D : ℤ) + 1) =
        a % ((D : ℤ) + 1) + 1 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [hadd, hsmall]
    exact Or.inl rfl
  · have htop : a % ((D : ℤ) + 1) = D := by omega
    rw [hadd, htop, Int.emod_self]
    exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

private theorem cycle_mod_adj (D : ℕ) (hD : 2 ≤ D) {a b : ℤ}
    (hab : a + 1 = b ∨ b + 1 = a) :
    CycleAdj D (a % ((D : ℤ) + 1)) (b % ((D : ℤ) + 1)) := by
  rcases hab with hab | hab
  · subst b
    exact cycle_mod_step D hD a
  · subst a
    exact cycleAdj_symm' (cycle_mod_step D hD b)

/-- Distance from the corner `(D,0)` on the square. -/
private def cornerHeight (D : ℕ) (x : ℤ × ℤ) : ℤ :=
  (D : ℤ) - x.1 + x.2

/-- Fold both lower corners to height zero. -/
private def foldedHeight (D : ℕ) (x : ℤ × ℤ) : ℤ :=
  min (x.1 + x.2) (cornerHeight D x)

private theorem cornerHeight_grid (D : ℕ) {x y : ℤ × ℤ} (hxy : GridAdj x y) :
    cornerHeight D x + 1 = cornerHeight D y ∨
      cornerHeight D y + 1 = cornerHeight D x := by
  rcases hxy with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
    simp only [cornerHeight] <;> omega

private theorem foldedHeight_grid (D : ℕ) (hEven : (D : ℤ) % 2 = 0)
    {x y : ℤ × ℤ} (hxy : GridAdj x y) :
    foldedHeight D x + 1 = foldedHeight D y ∨
      foldedHeight D y + 1 = foldedHeight D x := by
  rcases hxy with ⟨h1, h2 | h2⟩ | ⟨h1, h2 | h2⟩ <;>
    simp only [foldedHeight, cornerHeight, min_def] <;>
    split_ifs <;> omega

private theorem square_color_le (D : ℕ) (hD : 2 ≤ D) (hEven : Even D)
    (w : ℤ × ℤ) (_hw : InSquare D w) (hle : w.1 ≤ w.2)
    (ht : Odd (w.1 + w.2) ∨ w.1 + w.2 = (D : ℤ)) :
    ∃ c : ℤ × ℤ → ℤ,
      (∀ x, InSquare D x → 0 ≤ c x ∧ c x ≤ D) ∧
      (∀ x y, InSquare D x → InSquare D y → SquareAdj D x y →
        CycleAdj D (c x) (c y)) ∧
      CycleAdj D (c (0, 0)) (c w) := by
  have hEven' := even_int_mod_two hEven
  rcases ht with hodd | hdiag
  · let c : ℤ × ℤ → ℤ := fun x => squareRamp D (cornerHeight D x)
    have hroot : c (0, 0) = D := by simp [c, cornerHeight, squareRamp]
    have hA : c ((D : ℤ), 0) = 0 := by simp [c, cornerHeight, squareRamp]
    have hZ : c (0, (D : ℤ)) = D := by
      have hgt : ¬ ((D : ℤ) + D ≤ D) := by omega
      have he : ((D : ℤ) + D) % 2 = 0 := by omega
      simp [c, cornerHeight, squareRamp, hgt, he]
    have hwodd : cornerHeight D w % 2 ≠ 0 := by
      rcases hodd with ⟨k, hk⟩
      dsimp [cornerHeight]
      omega
    have hwgt : (D : ℤ) < cornerHeight D w := by
      dsimp [cornerHeight] at hwodd ⊢
      omega
    have hcw : c w = 0 := by
      simp only [c, squareRamp, if_neg (not_le.mpr hwgt), if_neg hwodd]
    refine ⟨c, ?_, ?_, ?_⟩
    · intro x hx
      apply squareRamp_range
      rcases hx with ⟨hx0, hxD, hy0, hyD⟩
      dsimp [cornerHeight]
      omega
    · intro x y _hx _hy hxy
      rcases hxy with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact squareRamp_adj D hEven' (cornerHeight_grid D hxy)
      · rw [hA, hZ]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rw [hZ, hA]
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · rw [hroot, hcw]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · let c : ℤ × ℤ → ℤ := fun x => foldedHeight D x % ((D : ℤ) + 1)
    have hdmod : (D : ℤ) % ((D : ℤ) + 1) = D :=
      Int.emod_eq_of_lt (by omega) (by omega)
    have hrootHeight : foldedHeight D (0, 0) = 0 := by
      simp [foldedHeight, cornerHeight]
    have hAHeight : foldedHeight D ((D : ℤ), 0) = 0 := by
      simp [foldedHeight, cornerHeight]
    have hZHeight : foldedHeight D (0, (D : ℤ)) = D := by
      dsimp [foldedHeight, cornerHeight]
      rw [min_eq_left (by omega)]
      omega
    have hwHeight : foldedHeight D w = D := by
      dsimp [foldedHeight, cornerHeight]
      rw [min_eq_left (by omega)]
      exact hdiag
    have hroot : c (0, 0) = 0 := by simp only [c, hrootHeight, Int.zero_emod]
    have hA : c ((D : ℤ), 0) = 0 := by simp only [c, hAHeight, Int.zero_emod]
    have hZ : c (0, (D : ℤ)) = D := by simp only [c, hZHeight, hdmod]
    have hcw : c w = D := by simp only [c, hwHeight, hdmod]
    refine ⟨c, ?_, ?_, ?_⟩
    · intro x _hx
      exact cycle_mod_range D (foldedHeight D x)
    · intro x y _hx _hy hxy
      rcases hxy with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact cycle_mod_adj D hD (foldedHeight_grid D hEven' hxy)
      · rw [hA, hZ]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      · rw [hZ, hA]
        exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · rw [hroot, hcw]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))

private theorem inSquare_swap {D : ℕ} {x : ℤ × ℤ} (hx : InSquare D x) :
    InSquare D x.swap := by
  rcases hx with ⟨hx0, hxD, hy0, hyD⟩
  exact ⟨hy0, hyD, hx0, hxD⟩

private theorem squareAdj_swap {D : ℕ} {x y : ℤ × ℤ} (hxy : SquareAdj D x y) :
    SquareAdj D x.swap y.swap := by
  rcases hxy with hxy | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · left
    rcases hxy with hxy | hxy
    · exact Or.inr hxy
    · exact Or.inl hxy
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

/-- Color the square and its additional corner edge by the odd cycle of length
`D + 1`, also making the root adjacent to any specified odd or diagonal point. -/
theorem square_color (D : ℕ) (hD : 2 ≤ D) (hEven : Even D)
    (w : ℤ × ℤ) (hw : InSquare D w)
    (ht : Odd (w.1 + w.2) ∨ w.1 + w.2 = (D : ℤ)) :
    ∃ c : ℤ × ℤ → ℤ,
      (∀ x, InSquare D x → 0 ≤ c x ∧ c x ≤ D) ∧
      (∀ x y, InSquare D x → InSquare D y → SquareAdj D x y →
        CycleAdj D (c x) (c y)) ∧
      CycleAdj D (c (0, 0)) (c w) := by
  by_cases hle : w.1 ≤ w.2
  · exact square_color_le D hD hEven w hw hle ht
  · have hle' : w.swap.1 ≤ w.swap.2 := by
      change w.2 ≤ w.1
      omega
    have ht' : Odd (w.swap.1 + w.swap.2) ∨ w.swap.1 + w.swap.2 = (D : ℤ) := by
      simpa only [Prod.fst_swap, Prod.snd_swap, add_comm] using ht
    obtain ⟨c, hc, hadj, hroot⟩ :=
      square_color_le D hD hEven w.swap (inSquare_swap hw) hle' ht'
    refine ⟨fun x => c x.swap, ?_, ?_, ?_⟩
    · intro x hx
      exact hc x.swap (inSquare_swap hx)
    · intro x y hx hy hxy
      exact hadj x.swap y.swap (inSquare_swap hx) (inSquare_swap hy) (squareAdj_swap hxy)
    · exact hroot

/-- A homomorphism to a longer odd cycle can be folded onto a shorter odd cycle. -/
theorem cycleColorable_mono {V : Type*} {G : SimpleGraph V} {D E : ℕ}
    (hDE : D ≤ E) (_hD : 2 ≤ D) (hEvenD : Even D) (hEvenE : Even E)
    (hG : CycleColorable G E) : CycleColorable G D := by
  have hd := even_int_mod_two hEvenD
  have he := even_int_mod_two hEvenE
  have h0 : squareRamp D 0 = 0 := by simp [squareRamp]
  have hE : squareRamp D (E : ℤ) = D := by
    unfold squareRamp
    split_ifs <;> omega
  obtain ⟨c, hc, hadj⟩ := hG
  refine ⟨fun v => squareRamp D (c v), ?_, ?_⟩
  · intro v
    exact squareRamp_range D (hc v).1
  · intro v w hvw
    change CycleAdj D (squareRamp D (c v)) (squareRamp D (c w))
    rcases hadj hvw with h | h | ⟨ha, hb⟩ | ⟨hb, ha⟩
    · exact squareRamp_adj D hd (Or.inl h)
    · exact squareRamp_adj D hd (Or.inr h)
    · rw [ha, hb, h0, hE]
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rw [ha, hb, h0, hE]
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- A two-coloring gives a coloring by any of these cycles. -/
theorem bipartite_cycleColorable {V : Type*} {G : SimpleGraph V} {D : ℕ}
    (hD : 2 ≤ D) (hG : G.IsBipartite) : CycleColorable G D := by
  obtain ⟨c⟩ := hG
  refine ⟨fun v => ((c v).val : ℤ), ?_, ?_⟩
  · intro v
    dsimp only
    have hv := (c v).isLt
    constructor <;> omega
  · intro v w hvw
    dsimp only
    have hv := (c v).isLt
    have hw := (c w).isLt
    have hne : (c v).val ≠ (c w).val := fun h => c.valid hvw (Fin.ext h)
    unfold CycleAdj
    omega

/-- The cycle on the labels `0,1,2` is a proper three-color palette. -/
theorem cycleColorable_two_colorable3 {V : Type*} {G : SimpleGraph V}
    (hG : CycleColorable G 2) : G.Colorable 3 := by
  obtain ⟨c, hc, hadj⟩ := hG
  let f : V → Fin 3 := fun v => ⟨(c v).toNat, by
    have hv := hc v
    omega⟩
  refine ⟨SimpleGraph.Coloring.mk f ?_⟩
  intro v w hvw heq
  have heq' : (c v).toNat = (c w).toNat := congrArg Fin.val heq
  have hv := hc v
  have hw := hc w
  have h := hadj hvw
  unfold CycleAdj at h
  omega

end Erdos74Proof
