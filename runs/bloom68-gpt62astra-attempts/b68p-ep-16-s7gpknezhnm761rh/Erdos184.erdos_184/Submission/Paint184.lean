import Submission.PaintAtoms184
import Submission.PaintPalette184

/-! Choose a single independent coloring satisfying all of the inventories and
palette tests. The numerical threshold is chosen before the vertex type. -/
namespace EG184.Painting

open Filter Topology Finset Label184
set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u

private theorem paint_scale : ∃ n : ℕ, ∀ t ≥ n, 10 ≤ t ∧ 26 * (t : ℝ)^2010 * decay t < 1 := by
  have h : Tendsto (fun t : ℕ => (t : ℝ)^2010 * Real.exp (-(t : ℝ))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2010).comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (10^26 : ℕ), h.eventually_lt_const (show (0 : ℝ) < 1/26 by norm_num)]
    with t ht hlt
  have h10 : 10 ≤ t := le_trans (by norm_num) ht
  have hn : 10^26 * t ≤ t^200 := by
    simpa only [pow_one] using Router.scale_le (by omega : 1 ≤ t) ht (by decide : 1 + 1 ≤ 200)
  have hn' : (10 : ℝ)^26 * t ≤ (t : ℝ)^200 := by exact_mod_cast hn
  have hd : decay t ≤ Real.exp (-(t : ℝ)) := by
    apply Real.exp_le_exp.mpr; linarith only [hn']
  refine ⟨h10, ?_⟩
  calc
    _ ≤ 26 * (t : ℝ)^2010 * Real.exp (-(t : ℝ)) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ < _ := by linarith only [hlt]

private theorem paint_at_scale {V : Type u} [Fintype V] {t : ℕ} (ht : 10 ≤ t)
    (budget : 26 * (t : ℝ)^2010 * decay t < 1) (J : Scene V t) (B : Smooth J) : Nonempty (Painted J B) := by
  let L := layerFamily J (show 8 ≤ t by omega)
  let I := palTests J B L
  let K := (J.keys B.H) ×ˢ (univ : Finset (Option Bool))
  let tests := I.disjSum K
  let good : (Finset V × Fin 5) ⊕ (Key V × Option Bool) → (V → Fin 5) → Prop :=
    Sum.elim (fun i => ListGood i.1 i.2) (fun i => KeyGood J B i.1 i.2)
  have htpos : 0 < t := by omega
  have count : tests.card ≤ 13 * t^2010 := by
    have hK : K.card ≤ 3 * t^2010 := by
      rw [show K.card = (J.keys B.H).card * 3 by simp [K, Fintype.card_option]]
      have hkeys := B.count.trans (Nat.pow_le_pow_right htpos (by decide : 220 ≤ 2010))
      omega
    rw [show tests.card = I.card + K.card from card_disjSum ..]
    have hI : I.card ≤ 10 * t^2010 := pal_count J B L ht
    omega
  have hd : 0 ≤ decay t := Real.exp_nonneg _
  have per (i) (hi : i ∈ tests) : (paintLaw V).prob (fun col => ¬good i col) ≤ 2*decay t := by
    cases i with
    | inl i => exact (pal_tail J B L ht (inl_mem_disjSum.mp hi)).trans (by linarith only [hd])
    | inr i => exact key_tail J B i.1 htpos (mem_product.mp (inr_mem_disjSum.mp hi)).1 i.2
  have small : ∑ i ∈ tests, (paintLaw V).prob (fun col => ¬good i col) < 1 := calc
    _ ≤ ∑ _i ∈ tests, 2*decay t := sum_le_sum per
    _ = tests.card * (2*decay t) := by simp
    _ ≤ (13*(t : ℝ)^2010) * (2*decay t) := mul_le_mul_of_nonneg_right (by exact_mod_cast count) (by positivity)
    _ = 26*(t : ℝ)^2010*decay t := by ring
    _ < _ := budget
  obtain ⟨col, _, hcol⟩ := (paintLaw V).exists_avoid tests (fun i col => ¬good i col) small
  have pal (i) (hi : i ∈ I) : ListGood i.1 i.2 col :=
    not_not.mp (hcol (.inl i) (inl_mem_disjSum.mpr hi))
  have key (k) (hk : k ∈ J.keys B.H) (kind : Option Bool) : KeyGood J B k kind col :=
    not_not.mp (hcol (.inr (k,kind)) (inr_mem_disjSum.mpr (mem_product.mpr ⟨hk, mem_univ _⟩)))
  refine ⟨⟨col, rich_of_pal J B L ht pal, fun k hk => key k hk none,
    fun k hk g => key k hk (some g), ?_, L, ?_⟩⟩
  · exact fun c hc x hx g => dense_of_pal J B L ht pal (nb_mem J L hc hx) g
  · intro c hc g
    exact ⟨dense_of_pal J B L ht pal (own_mem J L hc) g,
      fun _ hp => dense_of_pal J B L ht pal (pred_mem J L hc hp) g⟩

end EG184.Painting

namespace EG184
universe u

/-- Uniform existence of a painted scene at all sufficiently large scales. -/
theorem painted_exists : ∃ t₀ : ℕ, ∀ {V : Type u} [Fintype V] {t : ℕ}, t₀ ≤ t →
    ∀ (J : Scene V t) (B : Smooth J), Nonempty (Painted J B) := by
  obtain ⟨t₀,h⟩ := Painting.paint_scale
  exact ⟨t₀, fun {V} _ {t} ht => Painting.paint_at_scale (h t ht).1 (h t ht).2⟩

end EG184
