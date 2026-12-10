import Submission.Proof.BalanceSwitchCore

/-! The three additive refund channels and the full finite selective step. -/
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
namespace Balance713
open Finset SimpleGraph
universe u
variable {V : Type u} [Fintype V]
attribute [local instance] Classical.propDecidable
noncomputable section

abbrev lambda : ℝ := 2/5

namespace Selective
variable {G : SimpleGraph V} {b M eta : ℝ}
variable (F : FundedPack G b M) (O : Ownership F.pack eta)

 def primary : WedgeKey V → ℝ := fun r =>
    ((generated F O).row r.1 / F.pack.demand r.1) * F.mu r

 theorem primary_nonneg (r : WedgeKey V) : 0 ≤ primary F O r :=
  mul_nonneg (div_nonneg ((generated F O).row_nonneg _) (F.pack.demand_nonneg _)) (F.mu_nonneg _)

 theorem primary_le_nu (ht : F.Tight) (r : WedgeKey V) : primary F O r ≤ nu F O r := by
  apply mul_le_mul_of_nonneg_right _ (F.mu_nonneg r)
  exact div_le_div_of_nonneg_right (row_le_A F O ht _) (F.pack.demand_nonneg _)

 theorem primary_le (ht : F.Tight) (r : WedgeKey V) : primary F O r ≤ F.mu r :=
  (primary_le_nu F O ht r).trans (nu_le F O r)

 theorem primary_off (r : WedgeKey V) (hr : r ∉ wedges G) : primary F O r = 0 := by
  simp only [primary,F.wedge_off r hr,mul_zero]

 theorem primary_funding (ht : F.Tight) (p : Sym2 V) :
    funding G (primary F O) p = (generated F O).row p := by
  rw [funding_eq_sum (primary_off F O)]
  simp only [primary,← mul_sum]
  rw [← funding_eq_sum F.wedge_off,ht p]
  by_cases hz : F.pack.demand p = 0
  · have ha := A_zero_of_T_zero F O hz
    have hb : (generated F O).row p = 0 := le_antisymm
      (by simpa [ha] using row_le_A F O ht p) ((generated F O).row_nonneg p)
    simp [hz,hb]
  · exact div_mul_cancel₀ _ hz

 def opposite : WedgeKey V → ℝ := fun r => (generated F O).transpose.root r.1 r.2 / 2

 theorem opposite_nonneg (r : WedgeKey V) : 0 ≤ opposite F O r :=
  div_nonneg ((generated F O).transpose.root_nonneg _ _) (by norm_num)

 theorem opposite_off (r : WedgeKey V) (hr : r ∉ wedges G) : opposite F O r = 0 := by
  simp only [opposite,(generated F O).transpose.root_supported r hr,zero_div]

 theorem opposite_funding (p : Sym2 V) :
    funding G (opposite F O) p = (generated F O).transpose.row p := by
  rw [funding_eq_sum (opposite_off F O)]
  simp only [opposite,← sum_div,Channel.total_root]
  ring

 def sigma : WedgeKey V → ℝ := fun r => O.light.balanced r + primary F O r + opposite F O r
 def raw : SquareWeight G := O.light.add (generated F O).pack
 def weight : SquareWeight G := (raw F O).scale lambda (by norm_num)
 def mu : WedgeKey V → ℝ := fun r => lambda * sigma F O r

 theorem sigma_nonneg (r : WedgeKey V) : 0 ≤ sigma F O r :=
  add_nonneg (add_nonneg (O.light.balanced_nonneg _) (primary_nonneg F O _)) (opposite_nonneg F O _)

 theorem sigma_off (r : WedgeKey V) (hr : r ∉ wedges G) : sigma F O r = 0 := by
  simp only [sigma,O.light.balanced_off r hr,primary_off F O r hr,opposite_off F O r hr,add_zero]

 theorem raw_off (q : SquareKey V) (hq : q ∉ squares G) : (raw F O).weight q = 0 := by
  simp only [raw,SquareWeight.add_weight,O.light_off q hq,(generated F O).pack_off q hq,add_zero]

 theorem raw_tight (ht : F.Tight) (p : Sym2 V) : funding G (sigma F O) p = (raw F O).demand p := by
  unfold sigma raw
  rw [funding_add,funding_add,O.light.balanced_tight,primary_funding F O ht,opposite_funding,
    SquareWeight.add_demand,Channel.pack_demand]
  ring

 theorem raw_activity (ht : F.Tight) (e : Sym2 V) :
    activity (raw F O) (sigma F O) e ≤ (5/2) * activity F.pack F.mu e := by
  have hl : (generated F O).pack.edgeLoad e ≤ O.assigned.pack.edgeLoad e + fundLoad G F.mu e := by
    calc
      _ = fundLoad G (fun r => (generated F O).root r.1 r.2) e := ((generated F O).root_load e).symm
      _ ≤ fundLoad G (fun r => O.c r.1 r.2 + nu F O r) e :=
        fundLoad_mono (fun r => root_le F O ht _ _) e
      _ = fundLoad G (fun r => O.c r.1 r.2) e + fundLoad G (nu F O) e := fundLoad_add _ _ _ _
      _ ≤ fundLoad G (fun r => O.assigned.root r.1 r.2) e + fundLoad G F.mu e :=
        add_le_add (fundLoad_mono (fun r => O.c_le_own _ _) e) (fundLoad_mono (nu_le F O) e)
      _ = _ := by rw [O.assigned.root_load]
  have hp := fundLoad_mono (G := G) (primary_le F O ht) e
  have hsplit : O.light.edgeLoad e + O.assigned.pack.edgeLoad e = F.pack.edgeLoad e := by
    rw [← SquareWeight.add_load,O.decomposition F.square_off]
  have hlight := O.light.edgeLoad_nonneg e
  have hheavy := O.assigned.pack.edgeLoad_nonneg e
  change (raw F O).edgeLoad e + fundLoad G (sigma F O) e ≤ _
  rw [raw,SquareWeight.add_load]
  unfold sigma
  rw [fundLoad_add,fundLoad_add,O.light.balanced_load]
  change _ + (_ + _ + fundLoad G (fun r => (generated F O).transpose.root r.1 r.2 / 2) e) ≤ _
  rw [(generated F O).opposite_load]
  unfold activity
  linarith

 theorem raw_mass_upper (ht : F.Tight) : (raw F O).mass ≤ F.pack.mass := by
  have h : (∑ p, (generated F O).row p) ≤ ∑ p, O.assigned.row p :=
    sum_le_sum (fun p _ => row_le_A F O ht p)
  rw [raw,SquareWeight.add_mass,Channel.pack_mass]
  have hs : O.light.mass + (∑ p, O.assigned.row p) = F.pack.mass := by
    rw [← Channel.pack_mass,← SquareWeight.add_mass,O.decomposition F.square_off]
  linarith

 theorem raw_mass_lower (ht : F.Tight) (hM : 0 < M) (heta : 0 < eta) :
    (1-1/(M*eta))*F.pack.mass ≤ (raw F O).mass := by
  have h : (1-1/(M*eta)) * (∑ p, O.assigned.row p) ≤ ∑ p, (generated F O).row p := by
    rw [mul_sum]; exact sum_le_sum (fun p _ => row_lower F O ht hM heta p)
  have hs : O.light.mass + (∑ p, O.assigned.row p) = F.pack.mass := by
    rw [← Channel.pack_mass,← SquareWeight.add_mass,O.decomposition F.square_off]
  rw [raw,SquareWeight.add_mass,Channel.pack_mass]
  have hn := O.light.mass_nonneg
  have hd : 0 ≤ 1/(M*eta) := by positivity
  nlinarith

 theorem raw_cap (_ht : F.Tight) (hb : 0 ≤ b) (hM : 0 < M) (heta : 0 < eta) (q : SquareKey V) :
    (raw F O).weight q ≤ (1+8/(M*eta))*b := by
  induction q using Sym2.inductionOn with
  | _ p r =>
    have h1 := generated_cap F O hb hM heta p r
    have h2 := generated_cap F O hb hM heta r p
    have h3 := (O.light_le s(p,r)).trans (F.weight_le hb _)
    change O.light.weight s(p,r) + ((generated F O).val p r + (generated F O).val r p) ≤ _
    simp only [div_eq_mul_inv] at h1 h2 ⊢
    nlinarith only [h1,h2,h3]

 theorem sigma_cap (ht : F.Tight) (hM : 0 < M) (heta : 0 < eta) (r : WedgeKey V) :
    sigma F O r ≤ eta/2 + 1/M + 1/(M*eta) := by
  have hl := O.light_q_le heta.le r.1 r.2
  have hp := (primary_le F O ht r).trans (F.mu_le hM r)
  have ho := cross_root_bound F O hM heta r.1 r.2
  unfold sigma SquareWeight.balanced opposite
  norm_num [div_eq_mul_inv] at hp ho ⊢
  linarith only [hl,hp,ho]

 theorem raw_q_bound (ht : F.Tight) (hM : 0 < M) (heta : 0 < eta) (p : Sym2 V) (v : V) :
    (raw F O).q p v ≤ F.pack.q p v / 2 + eta/2 + 1/M + 2/(M*eta) := by
  have hl := O.light_c_half heta.le p v
  have hp := (nu_le F O (p,v)).trans (F.mu_le hM (p,v))
  have hr := root_le F O ht p v
  have ho := cross_root_bound F O hM heta p v
  rw [raw,SquareWeight.add_q,Channel.pack_q]
  linarith

 theorem tight (ht : F.Tight) (p : Sym2 V) : funding G (mu F O) p = (weight F O).demand p := by
  unfold mu weight
  rw [funding_scale,raw_tight F O ht,SquareWeight.scale_demand]

 theorem activity_le (ht : F.Tight) (e : Sym2 V) :
    activity (weight F O) (mu F O) e ≤ activity F.pack F.mu e := by
  have h := raw_activity F O ht e
  unfold mu
  rw [activity,weight,SquareWeight.scale_load,fundLoad_scale]
  unfold activity at h ⊢
  norm_num only [lambda] at *
  linarith

 theorem mass_lower (ht : F.Tight) (hM : 0 < M) (heta : 0 < eta) :
    lambda*(1-1/(M*eta))*F.pack.mass ≤ (weight F O).mass := by
  rw [weight,SquareWeight.scale_mass]
  have h := mul_le_mul_of_nonneg_left (raw_mass_lower F O ht hM heta) (show (0:ℝ) ≤ lambda by norm_num)
  simpa only [mul_assoc] using h

 theorem mass_upper (ht : F.Tight) : (weight F O).mass ≤ lambda*F.pack.mass := by
  rw [weight,SquareWeight.scale_mass]
  exact mul_le_mul_of_nonneg_left (raw_mass_upper F O ht) (by norm_num)

 theorem cap (ht : F.Tight) (hb : 0 ≤ b) (hM : 0 < M) (heta : 0 < eta) (q : SquareKey V) :
    (weight F O).weight q ≤ lambda*(1+8/(M*eta))*b := by
  exact (mul_le_mul_of_nonneg_left (raw_cap F O ht hb hM heta q) (show (0:ℝ) ≤ lambda by norm_num)).trans_eq (by ring)

 theorem mu_cap (ht : F.Tight) (hM : 0 < M) (heta : 0 < eta) (r : WedgeKey V) :
    mu F O r ≤ lambda*(eta/2 + 1/M + 1/(M*eta)) :=
  mul_le_mul_of_nonneg_left (sigma_cap F O ht hM heta r) (by norm_num)

 theorem q_bound (ht : F.Tight) (hM : 0 < M) (heta : 0 < eta) (p : Sym2 V) (v : V) :
    (weight F O).q p v ≤ F.pack.q p v / 5 + lambda*(eta/2+1/M+2/(M*eta)) := by
  rw [weight,SquareWeight.scale_q]
  have h := raw_q_bound F O ht hM heta p v
  dsimp [lambda]
  linarith

/-- Packaging the actual constructed objects after checking only two scalar
bounds. This does not assume an output certificate or a normal form. -/
def packWithCaps (ht : F.Tight) (hb : 0 ≤ b) (hM : 0 < M) (heta : 0 < eta)
    (b' N : ℝ) (hc : lambda*(1+8/(M*eta))*b ≤ b')
    (hm : lambda*(eta/2+1/M+1/(M*eta)) ≤ 1/N) : FundedPack G b' N where
  pack := weight F O
  mu := mu F O
  mu_nonneg r := mul_nonneg (by norm_num) (sigma_nonneg F O r)
  square_off q hq := by simp only [weight,SquareWeight.scale_weight,raw_off F O q hq,mul_zero]
  wedge_off r hr := by simp only [mu,sigma_off F O r hr,mul_zero]
  square_cap q _ := (cap F O ht hb hM heta q).trans hc
  wedge_cap r _ := (mu_cap F O ht hM heta r).trans hm
  budget e he := (activity_le F O ht e).trans (F.budget e he)
  funded p := (tight F O ht p).ge

 theorem packWithCaps_tight (ht : F.Tight) (hb : 0 ≤ b) (hM : 0 < M) (heta : 0 < eta)
    (b' N : ℝ) (hc : lambda*(1+8/(M*eta))*b ≤ b')
    (hm : lambda*(eta/2+1/M+1/(M*eta)) ≤ 1/N) :
    (packWithCaps F O ht hb hM heta b' N hc hm).Tight := tight F O ht
end Selective
end
end Balance713
