import Submission.Proof.SlotCost15
/-! From a bad Selberg-square pair at an actual grid level to an affordable
thinning test on the exact quotient interval, with the catalog's own label types. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.SlotCost15
open Finset Filter Erdos970.HistLink15 Erdos970.CostPoly15 Erdos970.Row15 Erdos970.PrimeBank15 Erdos970.ShelfGrid15
open scoped Classical
noncomputable section

theorem coords {w:ℝ} {r:List ℕ} {t:ℕ} (hp:r∈Pattern16.pats (lc w) (labels w) t) :
    ∀ k∈r, ∃p∈medium w, primeCost w p=k := by
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (mem_filter.mp hp).1)
  intro k hk; obtain ⟨p,hp,hk⟩ := List.mem_map.mp hk; exact ⟨p,p.prop,hk⟩

/-- Uniform one-label rate laws on actual medium prime labels, including the
`g(p) ≤ h_k u` condition in the centered-mask analysis. -/
theorem atom (w:ℝ) (hw:1≤w) {p:ℕ} (hp:p∈medium w) :
    let h := rate w (primeCost w p)
    0<h ∧ h≤1 ∧ (p:ℝ)⁻¹ ≤ h*w^(-(997:ℝ)/1000) ∧
    w^((997:ℝ)/1000) ≤ h*(p:ℝ) ∧ h*(p:ℝ) ≤ w^((999:ℝ)/1000) := by
  have h0 := zero_lt_one.trans_le hw
  have ht := height w hw hp; obtain ⟨hp0,hp1,hfee⟩ := rate_range w hw hp
  refine ⟨hp0,hp1,?_,ht,hfee⟩
  have pp : 0<(p:ℝ) := by exact_mod_cast (mem_filter.mp hp).2.pos
  rw [show -(997:ℝ)/1000= -(997/1000:ℝ) by ring,Real.rpow_neg h0.le,←div_eq_mul_inv,(le_div_iff₀ (Real.rpow_pos_of_pos h0 _)),mul_comm,←div_eq_mul_inv,div_le_iff₀ pp]
  exact ht

structure Ticket (w:ℝ) (N K t:ℕ) (r:List ℕ) : Prop where
  fixed : r∈words K K
  nonempty : r≠[]
  order : r.Pairwise (·≥·)
  actual : r∈Pattern16.pats (lc w) (labels w) t
  length : r.length≤K
  price : r.sum≤t
  observation : w^((1:ℝ)/1000) ≤ N*(r.map (rate w)).prod

/-- No extra assumption about profile affordability or upper slot lengths: both
follow from the literal pair level, even at integral price boundaries. The first
alternative is the actual F0 obstruction and the other the fully typed F_r test. -/
theorem grid_anomaly (K:ℕ) (δ c₀:ℝ) (hd:0<δ) (hc0:0<c₀) :
    ∃ε>0, ∀ᶠ w:ℝ in atTop, ∀ (b N Y d e:ℕ) (a:ℤ), 1<b → 0<N → w=base b N →
      0<d → 0<e → d≤Y.sqrt → e≤Y.sqrt →
      let q := d.lcm e
      let t := level b Y.sqrt d e /N
      let n := size a Y q
      t≤K → w^c₀ ≤ n → (∀p∈small (w^2),¬p∣q) →
      (Y:ℝ)*V (small w)*(clip w t+δ)/q < |disc (Z a Y (small (w^2))) ((Y:ℝ)*V (small (w^2))) q| →
      (n:ℝ)≤w^(K+1) ∧
      (ε*n*V (small w) < |((avoid (slotHit a q) (small w) n).card:ℝ) - n*V (small w)| ∨
       ∃r, Ticket w n K t r ∧ ε*n*V (small w) < |typedDefect (slotHit a q) w n r|) := by
  obtain ⟨ε,he,h⟩ := typed_diagnostic K δ c₀ hd hc0
  refine ⟨ε,he,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with w h hw b N Y d e a hb hN hbase hD hE hdR heR q t n ht hs hf hbad
  subst w
  refine ⟨by exact_mod_cast slot_compact hb hN a hD hE ht,?_⟩
  rcases h a Y (d.lcm e) _ (Nat.lcm_pos hD hE) ht hs hf with good|core|⟨r,hr,hne,ho,hp,hsum,bad⟩
  · exact (not_lt_of_ge good hbad).elim
  · exact Or.inl core
  have hlen : r.length≤r.sum := List.length_le_sum_of_one_le r (by
    intro k hk; obtain ⟨p,hm,heq⟩ := coords hp k hk; rw [←heq]; exact le_trans (by decide : 1≤2) (cost_power _ hw hm).2.2)
  have hbudget := slot_rpow (N:=N) (Y:=Y) (by omega : 0<b) a hD hE hdR heR (Nat.sqrt_le Y)
  exact Or.inr ⟨r,⟨hr,hne,ho,hp,hlen.trans (hsum.trans ht),hsum,by
    simpa only [show (1:ℝ)/(2*↑J)=1/1000 by norm_num [J]] using affordable _ hw hbudget hne hsum⟩,bad⟩

#print axioms atom
#print axioms grid_anomaly
end
end Erdos970.SlotCost15
