import FormalConjecturesUtil

/-! Seven finite registers and their one-register equal-distance moves. -/
namespace Back97
open scoped BigOperators
noncomputable section
abbrev Word := Fin 7 → Fin 9
abbrev Factors := Fin 7 → Fin 9 → ℂ
def occ (w : Word) := Finset.univ.filter (fun (i : Fin 7) => 3 ≤ (w i).val)
def numOcc (w : Word) := (occ w).card
def prod (F : Factors) (w : Word) : ℂ := ∏ i, F i (w i)
abbrev Site := {w : Word // numOcc w = 3 ∨ numOcc w = 4}
def pos (F : Factors) (s : Site) : ℂ := if numOcc s.1 = 3 then prod F s.1 else -9 * prod F s.1

def goodInsert (d : Fin 4) : Fin 9 := ⟨d.val + 3, by omega⟩
def badInsert (d : Fin 9) : Fin 9 := if d = 1 then 7 else 8
def owner (d : Fin 9) : Fin 9 := if d = 5 then 1 else if d = 6 then 2 else 0

structure StarLaws (F : Factors) : Prop where
  good (i : Fin 7) (d : Fin 4) : ‖F i 0 + 9 * F i (goodInsert d)‖ = ‖F i 0 + 9 * F i 3‖
  bad (i : Fin 7) (d : Fin 9) (h₁ : d ≠ 0) (h₂ : d.val < 3) :
    ‖F i d + 9 * F i (badInsert d)‖ = 10 * ‖F i d‖
  del (i : Fin 7) (d : Fin 9) (h : 3 ≤ d.val) :
    ‖F i (owner d) + 9 * F i d‖ = 10 * ‖F i d‖

private theorem occ_insert {w : Word} {i : Fin 7} {d : Fin 9}
    (h : (w i).val < 3) (hd : 3 ≤ d.val) :
    numOcc (Function.update w i d) = numOcc w + 1 := by
  have hs : occ (Function.update w i d) = insert i (occ w) := by
    ext j
    by_cases hj : j = i
    · simp [hj, occ, hd]
    · simp [occ, hj]
  have hh : i ∉ occ w := by simp [occ, not_le.mpr h]
  simp [numOcc, hs, hh]

private theorem occ_delete {w : Word} {i : Fin 7} {d : Fin 9}
    (h : 3 ≤ (w i).val) (hd : d.val < 3) :
    numOcc (Function.update w i d) = numOcc w - 1 := by
  have hs : occ (Function.update w i d) = (occ w).erase i := by
    ext j
    by_cases hj : j = i
    · simp [hj, occ, not_le.mpr hd]
    · simp [occ, hj]
  have hh : i ∈ occ w := by simp [occ, h]
  simp [numOcc, hs, hh]

private def part (F : Factors) (w : Word) (i : Fin 7) := ∏ j ∈ Finset.univ.erase i, F j (w j)
private lemma prod_part (F : Factors) (w : Word) (i : Fin 7) :
    prod F w = F i (w i) * part F w i :=
  (Finset.mul_prod_erase _ (fun j => F j (w j)) (Finset.mem_univ i)).symm
private lemma prod_upd (F : Factors) (w : Word) (i : Fin 7) (d : Fin 9) :
    prod F (Function.update w i d) = F i d * part F w i := by
  rw [prod_part F _ i, Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
private lemma ins_norm (F : Factors) (w : Word) (i : Fin 7) (d : Fin 9) :
    ‖prod F w - -9 * prod F (Function.update w i d)‖ = ‖F i (w i) + 9 * F i d‖ * ‖part F w i‖ := by
  rw [prod_part F w i, prod_upd, ← norm_mul]; congr 1; ring
private lemma del_norm (F : Factors) (w : Word) (i : Fin 7) (d : Fin 9) :
    ‖-9 * prod F w - prod F (Function.update w i d)‖ = ‖F i d + 9 * F i (w i)‖ * ‖part F w i‖ := by
  rw [prod_part F w i, prod_upd, ← norm_mul, ← norm_neg ((F i d + 9 * F i (w i)) * part F w i)]; congr 1; ring
private lemma upd_inj {w : Word} (t : Fin 4 → Fin 7) (ht : Function.Injective t)
    (d : Fin 4 → Fin 9) (hd : ∀ a, d a ≠ w (t a)) :
    Function.Injective (fun a => Function.update w (t a) (d a)) := by
  intro a b he
  by_contra h
  have hab : t a ≠ t b := fun h' => h (ht h')
  exact hd a (by simpa [Function.update_of_ne hab] using congrFun he (t a))
private lemma choose_slots (s : Finset (Fin 7)) (h : s.card = 4) :
    ∃ t : Fin 4 → Fin 7, Function.Injective t ∧ ∀ i, t i ∈ s := by
  let e : Fin 4 ≃ ↥s := (finCongr h.symm).trans s.equivFin.symm
  exact ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective, fun i => (e i).property⟩

/-- Distinctness here concerns words only; the metric separation is independent. -/
theorem wordStars {F : Factors} (law : StarLaws F) (s : Site) :
    ∃ (g : Fin 4 → Site) (r : ℝ), Function.Injective g ∧
      (∀ k, g k ≠ s) ∧ ∀ k, ‖pos F s - pos F (g k)‖ = r := by
  let w := s.val
  rcases s.property with hlo | hhi
  · change numOcc w = 3 at hlo
    by_cases hg : ∃ i, w i = 0
    · obtain ⟨i, hi⟩ := hg
      let u (d : Fin 4) := Function.update w i (goodInsert d)
      have hu (d) : numOcc (u d) = 4 :=
        (occ_insert (w := w) (i := i) (by simp [hi]) (by simp [goodInsert])).trans (by omega)
      let g (d : Fin 4) : Site := ⟨u d, Or.inr (hu d)⟩
      refine ⟨g, ‖F i 0 + 9 * F i 3‖ * ‖part F w i‖, ?_, ?_, ?_⟩
      · intro a b he
        have he' := congrArg (fun z : Site => z.val i) he
        change Function.update w i (goodInsert a) i = Function.update w i (goodInsert b) i at he'
        simp at he'
        apply Fin.ext
        simpa [goodInsert] using congrArg Fin.val he'
      · intro d he
        have he' : numOcc (u d) = numOcc w := congrArg (fun z : Site => numOcc z.val) he
        have := hu d; omega
      · intro d
        change ‖(if numOcc w = 3 then _ else _) - (if numOcc (u d) = 3 then _ else _)‖ = _
        rw [if_pos hlo, if_neg (show numOcc (u d) ≠ 3 by rw [hu]; decide), ins_norm F w i (goodInsert d), hi, law.good]
    · let vac := Finset.univ.filter fun i : Fin 7 => ¬ 3 ≤ (w i).val
      have hc : vac.card = 4 := by
        have ht := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 7))) (fun i => 3 ≤ (w i).val)
        change numOcc w + vac.card = _ at ht
        simp only [Finset.card_univ, Fintype.card_fin] at ht
        omega
      obtain ⟨t, ht, hmem⟩ := choose_slots vac hc
      have hm (d : Fin 4) : (w (t d)).val < 3 := Nat.lt_of_not_ge (Finset.mem_filter.mp (hmem d)).2
      let b (d : Fin 4) := badInsert (w (t d))
      have hb (d : Fin 4) : 3 ≤ (b d).val := by dsimp [b,badInsert]; split <;> decide
      let u (d : Fin 4) := Function.update w (t d) (b d)
      have hu (d) : numOcc (u d) = 4 := (occ_insert (hm d) (hb d)).trans (by omega)
      let g (d : Fin 4) : Site := ⟨u d, Or.inr (hu d)⟩
      refine ⟨g, 10 * ‖prod F w‖, ?_, ?_, ?_⟩
      · intro a c he
        apply upd_inj (w := w) t ht b (fun d h => by have h' := hb d; rw [h] at h'; have := hm d; omega)
        exact congrArg Subtype.val he
      · intro d he
        have he' : numOcc (u d) = numOcc w := congrArg (fun z : Site => numOcc z.val) he
        have := hu d; omega
      · intro d
        change ‖(if numOcc w = 3 then _ else _) - (if numOcc (u d) = 3 then _ else _)‖ = _
        rw [if_pos hlo, if_neg (show numOcc (u d) ≠ 3 by rw [hu]; decide), ins_norm, law.bad _ _ (fun h => hg ⟨t d, h⟩) (hm d), prod_part F w (t d), norm_mul]
        ring
  · change numOcc w = 4 at hhi
    obtain ⟨t, ht, hmem⟩ := choose_slots (occ w) hhi
    have hm (d : Fin 4) : 3 ≤ (w (t d)).val := (Finset.mem_filter.mp (hmem d)).2
    let b (d : Fin 4) := owner (w (t d))
    have hb (d : Fin 4) : (b d).val < 3 := by
      dsimp [b, owner]
      by_cases h : w (t d) = 5 <;> by_cases h' : w (t d) = 6 <;> simp [h, h']
    let u (d : Fin 4) := Function.update w (t d) (b d)
    have hu (d) : numOcc (u d) = 3 := (occ_delete (hm d) (hb d)).trans (by omega)
    let g (d : Fin 4) : Site := ⟨u d, Or.inl (hu d)⟩
    refine ⟨g, 10 * ‖prod F w‖, ?_, ?_, ?_⟩
    · intro a c he
      apply upd_inj (w := w) t ht b (fun d h => by have h' := hb d; rw [h] at h'; have := hm d; omega)
      exact congrArg Subtype.val he
    · intro d he
      have he' : numOcc (u d) = numOcc w := congrArg (fun z : Site => numOcc z.val) he
      have := hu d; omega
    · intro d
      change ‖(if numOcc w = 3 then _ else _) - (if numOcc (u d) = 3 then _ else _)‖ = _
      rw [if_neg (show numOcc w ≠ 3 by omega), if_pos (hu d), del_norm, law.del _ _ (hm d), prod_part F w (t d), norm_mul]
      ring

end
end Back97
