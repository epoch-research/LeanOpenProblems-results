import Submission.E101.Model.SceneSampleBasic

/-! # Exact rational windows for physically floored crossings -/
namespace E101.Model
open Process Stationary Scenery MeasureTheory Set Filter
open scoped ENNReal Topology Classical
noncomputable section

def factorialScale (n : ℕ) : ℝ := n.factorial

theorem factorialScale_pos (n : ℕ) : 0 < factorialScale n := by unfold factorialScale; exact_mod_cast n.factorial_pos

theorem tendsto_factorialScale : Tendsto factorialScale atTop atTop :=
  tendsto_natCast_atTop_atTop.comp factorial_tendsto_atTop

private theorem eventually_integer_edge (a : ℚ) : ∀ᶠ n in atTop, ∃ k : ℤ, (a:ℝ)*factorialScale n = k := by
  filter_upwards [eventually_ge_atTop a.den] with n hn
  obtain ⟨m,hm⟩ := Nat.dvd_factorial a.den_pos hn
  refine ⟨a.num * (m:ℤ), ?_⟩
  rw [factorialScale,hm,Rat.cast_def]; push_cast; field_simp

def floorSite (P : Plane) : Cell := (⌊P.1⌋,⌊P.2⌋)

theorem sub_mem_unit_iff (P : Plane) (g : Cell) : P - ((g.1:ℝ),(g.2:ℝ)) ∈ crossSquare 1 ↔ floorSite P = g := by
  have axis (t : ℝ) (k : ℤ) : t - k ∈ Ico 0 1 ↔ ⌊t⌋ = k := by rw [Int.floor_eq_iff]; exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,fun h => ⟨by linarith [h.1],by linarith [h.2]⟩⟩
  exact (and_congr (axis ..) (axis ..)).trans (Prod.ext_iff (x := floorSite P) (y := g)).symm

/-- Flooring changes neither membership bit when the four physical edges are integers. -/
def FloorWindow (W : Window) (R : ℝ) : Prop := ∀ P : Plane,
  (P.1/R,P.2/R) ∈ W.region ↔ location R (floorSite P) ∈ W.region

theorem eventually_floorWindow (W : Window) : ∀ᶠ n in atTop, FloorWindow W (factorialScale n) := by
  filter_upwards [eventually_integer_edge W.1.1.1,eventually_integer_edge W.1.1.2,eventually_integer_edge W.2.1.1,eventually_integer_edge W.2.1.2]
    with n h₁ h₂ h₃ h₄ P
  let R := factorialScale n
  have axis (a b t : ℝ) (ha : ∃ k : ℤ, a*R = k) (hb : ∃ k : ℤ, b*R = k) : t/R ∈ Ico a b ↔ (⌊t⌋:ℝ)/R ∈ Ico a b := by
    obtain ⟨k,hk⟩ := ha; obtain ⟨l,hl⟩ := hb
    have hr : 0 < R := factorialScale_pos n
    simp only [mem_Ico,le_div_iff₀ hr,div_lt_iff₀ hr,hk,hl,Int.cast_le,Int.cast_lt,Int.le_floor,Int.floor_lt]
  exact and_congr (axis _ _ _ h₁ h₂) (axis _ _ _ h₃ h₄)

theorem site_sum_eq {Y : Type*} [AddCommMonoid Y] (W : Window) (R : ℝ) (hR : 0 < R) (P : Plane) (h : FloorWindow W R) (y : Y) :
    (∑ k ∈ Finset.range (W.width R), ∑ l ∈ Finset.range (W.height R), if floorSite P = W.site R k l then y else 0) =
      if (P.1/R,P.2/R) ∈ W.region then y else 0 := by
  rw [← Finset.sum_product']
  by_cases hp : (P.1/R,P.2/R) ∈ W.region
  · obtain ⟨k,hk,l,hl,he⟩ := (location_mem_region_iff W hR _).mp ((h P).mp hp)
    rw [if_pos hp,Finset.sum_eq_single_of_mem (k,l) (Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk,Finset.mem_range.mpr hl⟩)]
    · exact if_pos he.symm
    · intro b _ hb; exact if_neg fun eb => hb ((W.site_injective R) (eb.symm.trans he.symm))
  · rw [if_neg hp]; apply Finset.sum_eq_zero; rintro ⟨k,l⟩ hkl; apply if_neg; intro e
    exact hp ((h P).mpr ((location_mem_region_iff W hR _).mpr ⟨k,Finset.mem_range.mp (Finset.mem_product.mp hkl).1,l,
      Finset.mem_range.mp (Finset.mem_product.mp hkl).2,e.symm⟩))

theorem crossWindow_region (W : Window) : CrossWindow W.region := by
  obtain ⟨⟨⟨a,b⟩,hab⟩,⟨⟨c,d⟩,hcd⟩⟩ := W
  have hab' : (a:ℝ) < b := by exact_mod_cast hab
  have hcd' : (c:ℝ) < d := by exact_mod_cast hcd
  refine ⟨measurableSet_rect ..,⟨|((a:ℝ))|+|((b:ℝ))|+|((c:ℝ))|+|((d:ℝ))|+1,?_⟩,?_⟩
  · rintro ⟨x,y⟩ ⟨hx,hy⟩
    have bound (x l h : ℝ) (hx : x ∈ Ico l h) : |x| ≤ |l|+|h| := abs_le.mpr ⟨by linarith [hx.1,neg_abs_le l,abs_nonneg h],by linarith [hx.2,le_abs_self h,abs_nonneg l]⟩
    linarith [bound _ _ _ hx,bound _ _ _ hy]
  · change volume (frontier (Ico (a:ℝ) b ×ˢ Ico (c:ℝ) d)) = 0
    have h (x y : ℝ) : volume {x,y} = 0 := ((Set.finite_singleton y).insert x).measure_zero _
    rw [frontier_prod_eq,Measure.volume_eq_prod]; apply measure_union_null <;> simp [frontier_Ico hab',frontier_Ico hcd',h]

end
end E101.Model
