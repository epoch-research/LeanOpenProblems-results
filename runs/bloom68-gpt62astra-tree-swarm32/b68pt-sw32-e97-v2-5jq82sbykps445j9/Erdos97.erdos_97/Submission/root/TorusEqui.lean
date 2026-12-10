import FormalConjecturesUtil
/-! # Four equidistant directions on a complex finite torus -/
namespace Torus97
noncomputable section
open scoped BigOperators
abbrev Ix := Fin 4 → Fin 8
def up (x : Ix) (i : Fin 4) : Ix := Function.update x i (x i + 1)
def pre (g : Fin 8 → ℂ) (k : Fin 8) : ℂ := ∏ j ∈ Finset.univ.filter (fun j => j < k), g j
def site (c a : Fin 3 → ℂ) (u : Fin 4 → Fin 8 → ℂ) (x : Ix) : ℂ :=
  ∑ r, c r * ∏ i, pre (fun j => 1 - a r / u i j) (x i)
lemma up_ne (x : Ix) (i : Fin 4) : up x i ≠ x := by
  intro h
  have e : x i + 1 = x i := by simpa [up] using congrFun h i
  exact (add_ne_left.mpr (by decide : (1 : Fin 8) ≠ 0)) e
lemma up_injective (x : Ix) : Function.Injective (up x) := by
  intro i j e
  by_contra hn
  have h : x i + 1 = x i := by
    simpa [up, Function.update_of_ne hn] using congrFun e i
  exact (add_ne_left.mpr (by decide : (1 : Fin 8) ≠ 0)) h
lemma pre_next (g : Fin 8 → ℂ) (hg : ∏ j, g j = 1) (k : Fin 8) : pre g (k+1) = pre g k * g k := by
  fin_cases k <;> simp [pre, Finset.prod_filter, Fin.prod_univ_succ] at * <;> simp_all [mul_assoc]
lemma prod_next (g : Fin 4 → Fin 8 → ℂ) (hg : ∀ i, ∏ j, g i j = 1) (x : Ix) (i : Fin 4) :
    (∏ l, pre (g l) (up x i l)) = (∏ l, pre (g l) (x l)) * g i (x i) := by
  rw [Finset.prod_eq_prod_sdiff_singleton_mul (Finset.mem_univ i) (fun l => pre (g l) (up x i l)),
      Finset.prod_eq_prod_sdiff_singleton_mul (Finset.mem_univ i) (fun l => pre (g l) (x l))]
  simp only [up, Function.update_self, pre_next (g i) (hg i)]
  rw [mul_assoc]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hn : j ≠ i := by simpa using (Finset.mem_sdiff.mp hj).2
  simp [Function.update_of_ne hn]
lemma site_sub_up (c a : Fin 3 → ℂ) (u : Fin 4 → Fin 8 → ℂ)
    (hm : ∀ r i, ∏ j, (1 - a r / u i j) = 1) (x : Ix) (i : Fin 4) :
    site c a u x - site c a u (up x i) =
    (∑ r, (c r * ∏ l, pre (fun j => 1 - a r / u l j) (x l)) * a r) / u i (x i) := by
  unfold site
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [prod_next (fun l j => 1 - a r / u l j) (hm r) x i]
  ring
lemma four (c a : Fin 3 → ℂ) (u : Fin 4 → Fin 8 → ℂ)
    (hu : ∀ i j, ‖u i j‖ = 1) (hm : ∀ r i, ∏ j, (1 - a r / u i j) = 1)
    (x : Ix) : ∃ s : Fin 4 → Ix, Function.Injective s ∧ (∀ i, s i ≠ x) ∧
      ∀ i, ‖site c a u x - site c a u (s i)‖ = ‖site c a u x - site c a u (s 0)‖ := by
  refine ⟨up x, up_injective x, up_ne x, ?_⟩
  intro i
  simp only [site_sub_up c a u hm, norm_div, hu]

end
end Torus97
