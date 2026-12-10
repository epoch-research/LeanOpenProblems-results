import Submission.Proof.SecantZoomBase

/-! # Optional disjoint-role contract for the external chart
Even if a pin changes slot between marks of the original table, it is enough
to have a static theorem where **one relation, including its kind**, is fixed
globally per physical pin. Independent three-color dedication costs 27.
-/
namespace SecantZoom
noncomputable section
open Finset
open scoped Classical
set_option backward.isDefEq.respectTransparency false

def Dedicated (T : Table) := ∃ color : ℂ → Fin 3, ∀ h ∈ T.sites, ∀ i, color (T.w h i) = i

def DedicatedChart : Prop := ∀ e : ℝ, 0 < e → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ T : Table,
  T.pins.card ≤ n → Dedicated T → ∀ (l : Slopes) (F : Frame) (z : ℂ → Pt),
  Reads T T.sites l F z → Set.InjOn z T.sites → (T.sites.card : ℝ) ≤ e*n^2

theorem StaticChart.dedicatedChart (h : StaticChart) : DedicatedChart := by
  intro ε he; obtain ⟨n₀,cap⟩ := h ε he
  exact ⟨n₀,fun n hn T hp _ => cap n hn T hp⟩

theorem dedicate (T : Table) : ∃ S : Finset ℂ, ∃ h : S ⊆ T.sites, T.sites.card ≤ 27*S.card ∧ Dedicated (T.restrict S h) := by
  let I := (T.pins : Set ℂ)
  let C := (univ : Finset (I → Fin 3))
  let color (χ : I → Fin 3) (p : ℂ) := if h : p ∈ T.pins then χ ⟨p,h⟩ else 0
  let good (χ : I → Fin 3) (h : ℂ) := ∀ i, color χ (T.w h i) = i
  let S χ := T.sites.filter (good χ); let G h := C.filter (fun χ => good χ h)
  have fiber (h : ℂ) (hh : h ∈ T.sites) : C.card ≤ 27*(G h).card := by
    let w (i : Fin 3) : I := ⟨T.w h i,T.pin_mem h hh i⟩
    have inj : Function.Injective w := fun _ _ eq => T.distinct h hh (congrArg Subtype.val eq)
    let fix (χ : I → Fin 3) (p : I) := if e : ∃ i, w i=p then e.choose else χ p
    let f (χ : I → Fin 3) := (fix χ,χ ∘ w)
    have atPin (χ : I → Fin 3) (i : Fin 3) : fix χ (w i) = i := by
      have e : ∃ j, w j=w i := ⟨i,rfl⟩; dsimp only [fix]; rw [dif_pos e]; exact inj e.choose_spec
    have ok (χ : I → Fin 3) : good (fix χ) h := by
      intro i; dsimp only [color]; rw [dif_pos (T.pin_mem h hh i)]; exact atPin χ i
    let A := G h ×ˢ (univ : Finset (Fin 3 → Fin 3))
    have lands : Set.MapsTo f C A := fun χ _ => mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,ok χ⟩,mem_univ _⟩
    have hinj : Set.InjOn f C := by
      intro χ _ ψ _ eq; funext p
      by_cases e : ∃ i, w i=p
      · obtain ⟨i,rfl⟩ := e; exact congrFun (congrArg Prod.snd eq) i
      · have h := congrFun (congrArg Prod.fst eq) p; simpa only [f,fix,dif_neg e] using h
    have n := card_le_card_of_injOn f lands hinj
    simpa [A,mul_comm] using n
  obtain ⟨χ,_,top⟩ := exists_max_image C (fun χ => (S χ).card) univ_nonempty
  have eq : ∑ h ∈ T.sites, (G h).card = ∑ ψ ∈ C, (S ψ).card := by
    calc _ = ∑ h ∈ T.sites, ∑ ψ ∈ C, (if good ψ h then 1 else 0 : ℕ) := by apply sum_congr rfl; intro h _; exact (sum_boole (R:=ℕ) _ _).symm
         _ = _ := by rw [sum_comm]; apply sum_congr rfl; intro ψ _; exact sum_boole (R:=ℕ) _ _
  have le := sum_le_sum fiber; rw [sum_const,nsmul_eq_mul,← mul_sum,eq] at le
  have h := le.trans (Nat.mul_le_mul_left _ (sum_le_card_nsmul C _ _ top))
  refine ⟨S χ,filter_subset ..,?_,color χ,fun _ hh => (mem_filter.mp hh).2⟩
  apply Nat.le_of_mul_le_mul_right (c:=C.card) _ (card_pos.mpr univ_nonempty)
  exact h.trans_eq (by simp; ring)

theorem DedicatedChart.staticChart (h : DedicatedChart) : StaticChart := by
  intro ε he; obtain ⟨n₀,cap⟩ := h (ε/27) (by positivity)
  refine ⟨n₀,fun n hn T hp l F z reads inj => ?_⟩
  obtain ⟨S,hs,hm,colors⟩ := dedicate T
  have pin : (T.restrict S hs).pins.card ≤ n := (card_le_card (T.used_subset hs)).trans hp
  have h := cap n hn _ pin colors l F z (fun h hh => reads h (hs hh)) (inj.mono hs)
  change (S.card:ℝ) ≤ _ at h; have hm' : (T.sites.card:ℝ) ≤ 27*S.card := by exact_mod_cast hm
  linarith
end
end SecantZoom
