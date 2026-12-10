import Submission.Proof.Priced15
/-! Normalization common to full-mask thinning, the integer catalog, and the true
Euler lower. The observed core mass is not used as an unconditional lower bound. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.SlotCost15
open Finset Filter Erdos970.HistLink15 Erdos970.CostPoly15 Erdos970.Row15 Erdos970.PrimeBank15 Erdos970.ShelfGrid15 Erdos970.Mertens10
open scoped Classical
noncomputable section

theorem Vlog : ∃ A>0, ∀w:ℝ,4≤w → A≤V (small w)*Real.log w := by
  obtain ⟨C,hC,hs⟩ := volume_sandwich
  have hp : 0<V (small 4) := by
    apply prod_pos; intro p hp; exact sub_pos.mpr ((inv_lt_one₀ (by exact_mod_cast (mem_filter.mp hp).2.pos)).mpr (by exact_mod_cast (mem_filter.mp hp).2.one_lt))
  have hl : 0<Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨V (small 4)*(Real.exp (-C/Real.log 4)*Real.log 4),by positivity,?_⟩
  intro w hw
  have hf (p:ℕ) : p∈small w ↔ p.Prime ∧ 0<(p:ℝ) ∧ (p:ℝ)≤w := mem_primeBand (by norm_num) (by linarith)
  have hf0 (p:ℕ) : p∈small 4 ↔ p.Prime ∧ 0<(p:ℝ) ∧ (p:ℝ)≤4 := mem_primeBand (by norm_num) (by norm_num)
  have hf1 (p:ℕ) : p∈primeBand 4 w ↔ p.Prime ∧ 4<(p:ℝ) ∧ (p:ℝ)≤w := mem_primeBand (by norm_num) (by linarith)
  have hh : Disjoint (small 4) (primeBand 4 w) := disjoint_left.mpr (by
    intro p hp1 hp2; linarith [((hf0 p).mp hp1).2.2,((hf1 p).mp hp2).2.1])
  have he : small w=small 4 ∪ primeBand 4 w := by
    ext p; rw [mem_union,hf,hf0,hf1]; constructor
    · rintro ⟨hp,h1,h2⟩; by_cases h:(p:ℝ)≤4
      · exact Or.inl ⟨hp,h1,h⟩
      · exact Or.inr ⟨hp,lt_of_not_ge h,h2⟩
    · rintro (⟨hp,h1,h2⟩|⟨hp,h1,h2⟩)
      · exact ⟨hp,h1,h2.trans hw⟩
      · exact ⟨hp,by linarith,h2⟩
  simp only [he, V, prod_union hh, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hp.le
  exact (le_div_iff₀ hl).mp (hs (by norm_num : 4 ≤ (4:ℝ)) hw).1

/-- An arbitrarily prescribed fixed slack constant fits *every* eventual polynomial
saving, before seeing either the signed row or the affordable profile. -/
theorem core_scale {α:ℝ} (hα:0<α) (B:ℝ) : ∀ᶠ w:ℝ in atTop, B*w^(-α)≤V (small w) := by
  obtain ⟨A,hA,h⟩ := Vlog
  let C := max B 1
  have hC : 0<C := zero_lt_one.trans_le (le_max_right ..)
  have hh := (isLittleO_log_rpow_atTop hα).bound (div_pos hA hC)
  filter_upwards [hh,eventually_ge_atTop (4:ℝ)] with w he hw
  have hwp : 0<w := by linarith
  have hwl : 0<Real.log w := Real.log_pos (by linarith)
  have hwr := Real.rpow_pos_of_pos hwp α
  simp only [Real.norm_eq_abs,abs_of_pos hwl,abs_of_pos hwr] at he
  have hcap : C*Real.log w ≤ A*w^α := by calc
    _ ≤ C*(A/C*w^α) := mul_le_mul_of_nonneg_left he hC.le
    _ = _ := by field_simp
  have hbound : C*Real.log w ≤ (V (small w)*w^α)*Real.log w := by
    exact hcap.trans ((mul_le_mul_of_nonneg_right (h _ hw) hwr.le).trans_eq (by ring))
  rw [Real.rpow_neg hwp.le,←div_eq_mul_inv,div_le_iff₀ hwr]
  exact (le_max_left ..).trans ((le_of_mul_le_mul_right hbound hwl))

theorem priced_prod (w:ℝ) (hw:1≤w) {N K t:ℕ} {r:List ℕ} (ht:t≤K) (T:Ticket w N K t r) :
    w^(-(K:ℝ)) ≤ (r.map (rate w)).prod ∧ (r.map (rate w)).prod ≤ 1 := by
  have hp := zero_lt_one.trans_le hw
  rw [rate_prod w hp]
  have hs : (r.sum:ℝ)≤(K:ℝ) := by exact_mod_cast T.price.trans ht
  have hl : r.length≤r.sum := List.length_le_sum_of_one_le _ (by
    intro k hk; obtain ⟨p,hp,heq⟩ := coords T.actual k hk; rw [←heq]; exact le_trans (by decide : 1≤2) (cost_power _ hw hp).2.2)
  have he : (r.length:ℝ)≤(r.sum:ℝ) := by exact_mod_cast hl
  constructor
  · apply Real.rpow_le_rpow_of_exponent_le hw; dsimp [J]; linarith [show 0≤(K:ℝ) by positivity,show 0≤(r.length:ℝ) by positivity]
  · apply Real.rpow_le_one_of_one_le_of_nonpos hw; dsimp [J]; linarith [show 0≤(r.sum:ℝ) by positivity]

/-- Optimized for the fixed-core sampler's normalization: either F0 is truly
bad, or the core mass U is large enough to compare any w^{-ν}-rarity threshold,
and the defect exceeds εU, not an arbitrarily small fraction of the ordinary count. -/
theorem normalized_anomaly (K:ℕ) (δ c₀:ℝ) (hd:0<δ) (hc0:0<c₀) :
    ∃ε>0, ∀ (B ν:ℝ), 0<ν → ∀ᶠ w:ℝ in atTop, ∀ (b N Y d e:ℕ) (a:ℤ),
      1<b → 0<N → w=base b N → 0<d → 0<e → d≤Y.sqrt → e≤Y.sqrt →
      let q := d.lcm e
      let t := level b Y.sqrt d e /N
      let n := size a Y q
      let U : ℝ := (avoid (slotHit a q) (small w) n).card
      t≤K → w^c₀ ≤ n → (∀p∈small (w^2),¬p∣q) →
      (Y:ℝ)*V (small w)*(clip w t+δ)/q < |disc (Z a Y (small (w^2))) ((Y:ℝ)*V (small (w^2))) q| →
      (n:ℝ)≤w^(K+1) ∧
      (ε*n*V (small w) < |U-n*V (small w)| ∨
       (0<U ∧ B*w^(-ν)*n≤U ∧ ∃r, Ticket w n K t r ∧ w^(-(K:ℝ)) ≤ (r.map (rate w)).prod ∧
         (r.map (rate w)).prod≤1 ∧ ε*U < |typedDefect (slotHit a q) w n r|)) := by
  obtain ⟨c,hc,h⟩ := grid_anomaly K δ c₀ hd hc0
  let ε := min (1/4:ℝ) (c/4)
  have he : 0<ε := lt_min (by norm_num) (by positivity)
  have he1 : ε≤1/4 := min_le_left ..
  have he2 : ε≤c/4 := min_le_right ..
  refine ⟨ε,he,fun B ν hν ↦ ?_⟩
  filter_upwards [h,core_scale hν (2*(max B 1)),eventually_ge_atTop (1:ℝ)] with w h hv hw b N Y d e a hb hN hwB hd he' hdR heR q t n U ht hs hf hbad
  obtain ⟨hup,hrest⟩ := h b N Y d e a hb hN hwB hd he' hdR heR ht hs hf hbad
  refine ⟨hup,?_⟩; by_cases hh : ε*n*V (small w) < |U-n*V (small w)|
  · exact Or.inl hh
  rw [not_lt,abs_le] at hh
  let x : ℝ := n*V (small w)
  have hn : 0<(n:ℝ) := (Real.rpow_pos_of_pos (zero_lt_one.trans_le hw) _).trans_le hs
  have hW := Real.rpow_pos_of_pos (zero_lt_one.trans_le hw) (-ν)
  have cc : 0 < max B 1 := zero_lt_one.trans_le (le_max_right ..)
  have hx : 0<x := mul_pos hn ((mul_pos (by positivity : 0<2*max B 1) hW).trans_le hv)
  have hnV : ε*n*V (small w)=ε*x := mul_assoc ..
  rw [hnV] at hh; change -(ε*x)≤U-x ∧ U-x≤ε*x at hh
  have hew := mul_le_mul_of_nonneg_right he1 hx.le
  have hu : x/2≤U ∧ U≤2*x := by constructor <;> linarith only [hh.1,hh.2,hew,hx]
  refine Or.inr ⟨by linarith only [hu.1,hx],?_,?_⟩
  · have hfee := (mul_le_mul_of_nonneg_right hv hn.le)
    have hB := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left B 1) hW.le) hn.le
    refine hB.trans ?_; dsimp [x] at hu; linarith only [hu.1,hfee]
  · rcases hrest with hcore|⟨r,T,bad⟩
    · have h := mul_le_mul_of_nonneg_right (show ε≤c by linarith) hx.le
      rw [mul_assoc] at hcore; change c*x < |U-x| at hcore; exact False.elim ((not_lt_of_ge ((abs_le.mpr hh).trans h)) hcore)
    · obtain ⟨rf,r1⟩ := priced_prod _ hw ht T
      have h1 := mul_le_mul_of_nonneg_left hu.2 he.le
      have h2 := mul_le_mul_of_nonneg_right he2 hx.le
      rw [mul_assoc] at bad; change c*x < _ at bad
      exact ⟨r,T,rf,r1,lt_of_le_of_lt (by nlinarith only [h1,h2,mul_nonneg hc.le hx.le]) bad⟩

#print axioms normalized_anomaly
#print axioms core_scale
#print axioms priced_prod
end
end Erdos970.SlotCost15
