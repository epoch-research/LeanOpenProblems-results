import Submission.Matching

/-!
# The three layers of the point set

There are four groups of nineteen indices. A profile selects fifteen indices in each group,
except that in layer 1 it selects sixteen in one distinguished group. Each group of fifteen
has a marker, chosen using the matching. The markers contribute extra factors to the product
except in the distinguished group of layers 0 and 1.

Starting in layer 0, add a selection in that group. Starting in layer 1, remove one of the
sixteen selections so that the removed index becomes the marker. Starting in layer 2, drop
one of the four markers. In each case there are four choices.
-/

namespace Erdos97.Construction
open Finset
noncomputable section

abbrev Index := Fin 4 × Fin 19
abbrev Profile := Fin 4 → Finset (Fin 19)
abbrev Marker := Finset (Fin 19) → Fin 19

@[ext] structure Site where
  layer : Fin 3
  slots : Profile
  hole : Fin 4
  canonical : layer = 2 → hole = 0
  size : ∀ d, (slots d).card = if layer = 1 ∧ d = hole then 16 else 15

namespace Site

instance : Finite Site :=
  Finite.of_injective (fun p : Site => (p.layer, p.slots, p.hole)) (by
    intro p q h
    simp only [Prod.mk.injEq] at h
    exact Site.ext h.1 h.2.1 h.2.2)

instance : Nonempty Site := by
  obtain ⟨U, _, hU⟩ := exists_subset_card_eq
    (by simp : 15 ≤ (univ : Finset (Fin 19)).card)
  exact ⟨⟨0, fun _ => U, 0, fun _ => rfl, fun _ => by simpa using hU⟩⟩

lemma eq_or_low {p q : Site} (hl : p.layer = q.layer) (hs : p.slots = q.slots)
    (hne : p ≠ q) : p.layer = 0 ∧ p.hole ≠ q.hole := by
  have hd : p.hole ≠ q.hole := fun h => hne (Site.ext hl hs h)
  refine ⟨?_, hd⟩
  have h1 : p.layer ≠ 1 := by
    intro h
    have e := p.size p.hole
    rw [hs, q.size] at e
    simp [hd, h] at e
  have h2 : p.layer ≠ 2 := fun h => hd ((p.canonical h).trans (q.canonical (hl ▸ h)).symm)
  omega

def singleProd (g : Index → ℂ) (U : Profile) : ℂ :=
  ∏ d, ∏ j ∈ U d, g (d, j)

def markedProd (F : Marker) (m : Index → ℂ) (U : Profile) (s : Finset (Fin 4)) : ℂ :=
  ∏ d ∈ s, m (d, F (U d))

def groups (p : Site) : Finset (Fin 4) :=
  if p.layer = 2 then univ else univ.erase p.hole

def missing (p : Site) (F : Marker) : Index := (p.hole, F (p.slots p.hole))

def base (p : Site) (F : Marker) (g m : Index → ℂ) : ℂ :=
  singleProd g p.slots * markedProd F m p.slots p.groups

def full (F : Marker) (g m : Index → ℂ) (U : Profile) : ℂ :=
  singleProd g U * markedProd F m U univ

def pos (p : Site) (F : Marker) (w : ℂ) (g m : Index → ℂ) : ℂ :=
  w ^ p.layer.val * p.base F g m

theorem low_eq_full {p : Site} (hp : p.layer = 0) (F : Marker) (g m : Index → ℂ) :
    p.base F g m * m (p.missing F) = full F g m p.slots := by
  simp only [base, full, mul_assoc, missing, groups, hp, if_neg (by decide : (0 : Fin 3) ≠ 2)]
  rw [markedProd, prod_erase_mul _ _ (mem_univ p.hole)]
  rfl

private theorem single_update (g : Index → ℂ) (U V : Profile) (d : Fin 4) (j : Fin 19)
    (h : ∀ e, e ≠ d → V e = U e) (hd : V d = insert j (U d)) (hj : j ∉ U d) :
    singleProd g V = singleProd g U * g (d, j) := by
  have hprod : (∏ e ∈ univ.erase d, ∏ k ∈ V e, g (e,k)) =
      ∏ e ∈ univ.erase d, ∏ k ∈ U e, g (e,k) := by
    apply prod_congr rfl
    intro e he
    rw [h e (mem_erase.mp he).1]
  unfold singleProd
  rw [← prod_erase_mul _ _ (mem_univ d), hprod, hd, prod_insert hj,
    ← prod_erase_mul univ (fun e => ∏ k ∈ U e, g (e,k)) (mem_univ d)]
  ring

private theorem marked_eq (F : Marker) (m : Index → ℂ) (U V : Profile) (d : Fin 4)
    (h : ∀ e, e ≠ d → V e = U e) :
    markedProd F m V (univ.erase d) = markedProd F m U (univ.erase d) := by
  apply prod_congr rfl
  intro e he
  rw [h e (mem_erase.mp he).1]

/-- The incidence part only needs the two families of circle equations, not any
convexity or separation. -/
theorem four (F : Marker)
    (hF : ∀ W : Finset (Fin 19), W.card = 16 →
        ∃ k : Fin 4 → Fin 19, Function.Injective k ∧
          ∀ l, k l ∈ W ∧ F (W.erase (k l)) = k l)
    (w : ℂ) (g h m : Index → ℂ) (hm : ∀ i, m i = g i * h i) (hm0 : ∀ i, m i ≠ 0)
    (r s : ℝ) (hg : ∀ i, ‖w * g i - 1‖ = r) (hh : ∀ i, ‖w * h i - 1‖ = r)
    (hr : ∀ i, ‖(m i)⁻¹ - w^2‖ = s) (p : Site) :
    ∃ (f : Fin 4 → Site) (R : ℝ), Function.Injective f ∧
      ∀ i, f i ≠ p ∧ ‖(f i).pos F w g m - p.pos F w g m‖ = R := by
  have hl : p.layer = 0 ∨ p.layer = 1 ∨ p.layer = 2 := by omega
  rcases hl with hl | hl | hl
  · have hc : (p.slots p.hole)ᶜ.card = 4 := by rw [card_compl, p.size, hl]; simp
    let e := (equivFinOfCardEq hc).symm
    let j (i) := (e i).val
    have hj (i) : j i ∉ p.slots p.hole := mem_compl.mp (e i).property
    let V (i) := Function.update p.slots p.hole (insert (j i) (p.slots p.hole))
    have hd (i) : V i p.hole = insert (j i) (p.slots p.hole) := by simp [V]
    have he (i d) (h : d ≠ p.hole) : V i d = p.slots d := by simp [V,h]
    have hf (i d) : ((V i) d).card = if (1 : Fin 3) = 1 ∧ d = p.hole then 16 else 15 := by
      by_cases h : d = p.hole
      · subst d
        rw [hd, card_insert_of_notMem (hj i), p.size, hl]; simp
      · rw [he i d h, p.size, hl]; simp [h]
    let f (i) : Site := ⟨1, V i, p.hole, by simp, hf i⟩
    refine ⟨f, ‖p.pos F w g m‖ * r, ?_, ?_⟩
    · intro i i' h
      have hv : V i p.hole = V i' p.hole := congrArg (fun q => q.slots p.hole) h
      rw [hd, hd] at hv
      exact e.injective (Subtype.ext ((insert_inj (hj i)).mp hv))
    · intro i
      refine ⟨fun h => ?_, ?_⟩
      · have hb : 1 = p.layer := congrArg Site.layer h
        simp [hl] at hb
      have hb : (f i).pos F w g m = p.pos F w g m * (w * g (p.hole, j i)) := by
        simp only [pos, base, groups, f, hl, if_neg (by decide : (1 : Fin 3) ≠ 2),
          if_neg (by decide : (0 : Fin 3) ≠ 2), Fin.val_one, Fin.val_zero,
          single_update g _ _ _ _ (he i) (hd i) (hj i), marked_eq F m _ _ _ (he i)]
        ring
      rw [hb, ← mul_sub_one, norm_mul, hg]
  · obtain ⟨k, hk, hh'⟩ := hF (p.slots p.hole) (by rw [p.size, hl]; simp)
    let V (i) := Function.update p.slots p.hole ((p.slots p.hole).erase (k i))
    have hd (i) : V i p.hole = (p.slots p.hole).erase (k i) := by simp [V]
    have he (i d) (h : d ≠ p.hole) : V i d = p.slots d := by simp [V,h]
    have hf (i d) : (V i d).card = if (2 : Fin 3) = 1 ∧ d = 0 then 16 else 15 := by
      by_cases h : d = p.hole
      · subst d
        rw [hd, card_erase_of_mem (hh' i).1, p.size, hl]; simp
      · rw [he i d h, p.size, hl]; simp [h]
    let f (i) : Site := ⟨2, V i, 0, fun _ => rfl, hf i⟩
    refine ⟨f, ‖p.pos F w g m‖ * r, ?_, ?_⟩
    · intro i i' h
      have hv : V i p.hole = V i' p.hole := congrArg (fun q => q.slots p.hole) h
      rw [hd, hd] at hv
      exact hk ((erase_inj _ (hh' i).1).mp hv)
    · intro i
      refine ⟨fun h => ?_, ?_⟩
      · have hb : 2 = p.layer := congrArg Site.layer h
        simp [hl] at hb
      have hmk : markedProd F m (V i) univ =
          markedProd F m p.slots (univ.erase p.hole) * m (p.hole, k i) := by
        unfold markedProd
        rw [← prod_erase_mul _ _ (mem_univ p.hole), hd, (hh' i).2]
        exact congrArg (· * m (p.hole, k i)) (marked_eq F m _ _ _ (he i))
      have hs : singleProd g p.slots = singleProd g (V i) * g (p.hole, k i) := by
        apply single_update g _ _ _ _ (fun d h => (he i d h).symm)
        · rw [hd, insert_erase (hh' i).1]
        · rw [hd]; exact notMem_erase _ _
      have hb : (f i).pos F w g m = p.pos F w g m * (w * h (p.hole, k i)) := by
        simp only [pos, base, groups, f, hl, if_neg (by decide : (1 : Fin 3) ≠ 2),
          if_true, Fin.val_one, Fin.val_two, hs, hmk, hm]
        ring
      rw [hb, ← mul_sub_one, norm_mul, hh]
  · have hf (i d : Fin 4) : (p.slots d).card = if (0 : Fin 3) = 1 ∧ d = i then 16 else 15 := by
      rw [p.size, hl]; simp
    let f (i) : Site := ⟨0, p.slots, i, by simp, hf i⟩
    refine ⟨f, ‖p.base F g m‖ * s, fun _ _ h => congrArg Site.hole h, ?_⟩
    intro i
    refine ⟨fun h => ?_, ?_⟩
    · have hb : 0 = p.layer := congrArg Site.layer h
      simp [hl] at hb
    have hb : (f i).base F g m * m (i, F (p.slots i)) = p.base F g m := by
      refine (low_eq_full (p := f i) rfl F g m).trans ?_
      simp [full, base, groups, f, hl]
    have hd : (f i).pos F w g m - p.pos F w g m =
        p.base F g m * ((m (i, F (p.slots i)))⁻¹ - w^2) := by
      simp only [pos, f, hl, Fin.val_zero, Fin.val_two, pow_zero, one_mul]
      rw [← hb]
      change (f i).base F g m - w^2 * ((f i).base F g m * m (i, F (p.slots i))) = _
      field_simp [hm0]
    rw [hd, norm_mul, hr]

end Site
end
end Erdos97.Construction
