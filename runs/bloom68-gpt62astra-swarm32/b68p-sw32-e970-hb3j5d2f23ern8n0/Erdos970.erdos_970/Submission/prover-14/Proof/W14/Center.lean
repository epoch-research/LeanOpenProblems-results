import Submission.Proof.W14.Measure
import Submission.Proof.Work8.Assemble
import Submission.Proof.Profile4.PrimeMass
/-! # The passed-slab decoder-to-center interface, at the physical square root

The only analytic inputs of the main interface are a uniform compact slab lower bound
and the fitted subcatalog of actual CRT quotient rows; no sieve distribution assumptions
are used in the secant geometry. -/
namespace Pass31.Macro14
noncomputable section
open Filter Finset Real

/-- Integer outer level and the actual passed-positive micro slab. -/
abbrev slab (X : ℕ) (B : ℝ) : Finset ℕ := D (root X) (B * log (Sec8.Room.L X))

abbrev Word := (p : ℕ) → ZMod p

def Reply (w : Word) (A : ℤ) (d p : ℕ) : Prop := w p = ((-(A / (d : ℤ)) : ℤ) : ZMod p)

instance reply_dec (w : Word) (A : ℤ) (d : ℕ) : DecidablePred (Reply w A d) := fun _ =>
  inferInstanceAs (Decidable (_ = _))

/-- Output expected from the local decoder and the Markov row selection. Neither the catalog nor
`T` is requested uniformly over different origins. `T`'s deficit is measured against ALL root
slab products, not just the products containing the markers. Agreement is *raw* harmonic mass. -/
def Fits (X : ℕ) (A : ℤ) (B ε : ℝ) (k : ℕ) : Prop :=
  ∃ (cat : Finset Word) (T : Finset ℕ), (cat.card : ℝ) ≤ Sec8.Room.scale 0.6 X ∧
    T ⊆ slab X B ∧
    (∑ d ∈ slab X B \ T, W (root X) d) ≤ ε * (X / Sec8.Room.L X^2) ∧
    ∀ d ∈ T, ∃ w ∈ cat, Sec8.Room.delta (3*(k:ℝ)) X ≤
      ∑ p ∈ (microSet X k).filter (Reply w A d), (1:ℝ)/p

/-- Weight room for every actual positive endpoint. -/
lemma weight_bound {X d : ℕ} {B : ℝ} (hX : 0 < X) (hL : 1 < Sec8.Room.L X)
    (_hB : 0 < B) (ht : 1 ≤ B * log (Sec8.Room.L X)) (hd : d ∈ slab X B) :
    W (root X) d ≤ (Sec8.Room.L X) ^ (2*B) := by
  obtain ⟨hd',hps⟩ := D_spec.mp hd
  have h := (mem_targetPaths.mp hps).2
  let e := (X:ℝ)/d
  have he : 0 < e := div_pos (Nat.cast_pos.mpr hX) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd'))
  have hE : (endState (root X) d.primeFactorsList.reverse).ell = log e := by
    rw [State.ell, endState_E,List.prod_reverse,Nat.prod_primeFactorsList hd']; rfl
  have ht' := h.le_ell
  have hu := h.ell_le
  rw [hE] at ht' hu
  have h₁ : 1 ≤ log e := ht.trans ht'
  change e / log e ^ 2 ≤ _
  calc
    e / log e ^ 2 ≤ e := div_le_self he.le (one_le_pow₀ h₁)
    _ = exp (log e) := (exp_log he).symm
    _ ≤ exp (2 * B * log (Sec8.Room.L X)) := exp_le_exp.mpr (hu.trans (by
      have hh := log_pos hL
      nlinarith [mul_pos _hB hh]))
    _ = _ := by rw [mul_comm (2*B), exp_mul, exp_log (zero_lt_one.trans hL)]

/-- Height cap in f129, with the rational marker and explicit mass of both height inputs. -/
def HasCenter (X : ℕ) (a ν : ℝ) (r : ℕ → ℤ) : Prop :=
  ∃ (u : ℤ) (v : ℕ), 0 < v ∧ IsCoprime u (v:ℤ) ∧
    max 2 (max (v:ℝ) (|((u:ℝ)/v)|/X)) ≤ (X:ℝ) ^ (0.001:ℝ) ∧
    (∑ p ∈ (band X a (1/2)).filter (fun p : ℕ => ¬ (p : ℤ) ∣ v*r p-u), (1:ℝ)/p) ≤ ν ∧
    1/160 ≤ ∑ p ∈ (band X 0.39 0.40).filter (fun p : ℕ => (p : ℤ) ∣ v*r p-u), (1:ℝ)/p ∧
    1/64 ≤ ∑ p ∈ (band X 0.15 0.16).filter (fun p : ℕ => (p : ℤ) ∣ v*r p-u), (1:ℝ)/p

private lemma height_of_scales {X : ℕ} (hX : 0 < X) {u : ℤ} {v : ℕ} (hv : 0 < v)
    {Z H : ℝ} (hZ : Z ≤ H) (h2 : 2 ≤ H) (hd : (v:ℝ) ≤ Z) (hn : (u.natAbs:ℝ) ≤ X * Z) :
    max 2 (max (v:ℝ) (|((u:ℝ)/v)|/X)) ≤ H := by
  refine max_le h2 (max_le (hd.trans hZ) ?_)
  have hvr : (1:ℝ) ≤ v := by exact_mod_cast hv
  have hXr : (0:ℝ) < X := by exact_mod_cast hX
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg v : (0:ℝ) ≤ v),← Int.cast_abs, ← Nat.cast_natAbs]
  apply le_trans _ hZ
  rw [div_le_iff₀ hXr,mul_comm Z]
  exact (div_le_self (Nat.cast_nonneg _) hvr).trans hn

/-- **Full compact-slab/fit-to-actual-center implication.** Arbitrary `a>0` and raw off tolerance
`ν>0` are fixed first; the required rejection budget is THEN fixed before the decoder parameters
`k,B`. Hence no uniformity in a growing k or B, and no circular choice of accuracy. -/
theorem near_center_of_fit {a ν : ℝ} (ha : 0 < a) (ha' : a ≤ 1/100) (hν : 0 < ν)
    (hs : SlabLower (5/a)) :
    ∃ ε > (0:ℝ), ∀ k : ℕ, 1 ≤ k → ∀ B > (0:ℝ), ∀ᶠ X : ℕ in atTop, ∀ (A : ℤ) (r : ℕ → ℤ),
      (∀ p ∈ band X a (1/2), (p:ℤ) ∣ A+r p) → Fits X A B ε k → HasCenter X a ν r := by
  classical
  have hM : OpenMertens := Profile4.prime_log_mass_discrepancy_open
  obtain ⟨m,hm,run⟩ := eventually_pair_mass ha ha' hs
  let ν' : ℝ := min ν (1/160)
  have hν' : 0 < ν' := lt_min hν (by norm_num)
  let ε : ℝ := ν'*(m*(1/10))/4
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hrecover : 4*ε/(m*(1/10)) = ν' := by dsimp [ε]; field_simp
  refine ⟨ε,hε,?_⟩
  intro k hk B hB
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hbd := Sec8.Room.eventually_bounds (b:=3*(k:ℝ)) (u:=40*(k:ℝ)) (a:=a/5)
    (q₀:=1/10) (c₀:=6) (z:=2*B) (ε:=ε) (s:=0.6) (t:=0.67) (r:=0.70)
    (by linarith) (by linarith) (by positivity) (by norm_num) (by norm_num) (by positivity)
    hε (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hz : ∀ᶠ X : ℕ in atTop, Sec8.Room.scale 0.70 X ≤ (X:ℝ)^(0.001:ℝ) := by
    have h := Sec8.Room.eventually_power_lt (by norm_num : (0.70:ℝ)<1) 1 (by norm_num : (0:ℝ)<0.001)
    filter_upwards [eventually_ge_atTop (1:ℕ),Sec8.Room.tendsto_L.eventually h] with x hx h
    have hx' : (0:ℝ)<x := by exact_mod_cast hx
    change exp ((log (x:ℝ))^_) ≤ _
    rw [rpow_def_of_pos hx',mul_comm (log (x:ℝ)),exp_le_exp]
    simpa [Sec8.Room.L] using h.le
  have hh2 := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.001)).comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
  have hR := (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hμ := hR.eventually (eventually_micro_center_weights hM)
  have hC := hR.eventually (eventually_microMass_bounds hM)
  have hmarkers := hR.eventually (eventually_aligned_pair hM ha ha')
  have hmass := hR.eventually (four_band_masses hM ha ha')
  have hpair := hR.eventually (run B hB)
  have ht := hR.eventually (eventually_micro hB zero_lt_one 1)
  filter_upwards [eventually_ge_atTop 2,hbd,hμ,hC,hmass,hpair,hmarkers,ht,hz,hh2] with
    X hX hroom hμ hC hmass hpairs hmarkers ht hz hh2 A r hlab hfit
  obtain ⟨cat,T,hcat,hT,hbad,hfit⟩ := hfit
  obtain ⟨hw,hprob⟩ := hμ k hk
  obtain ⟨hl,hC⟩ := hC k hk
  let S := microSet X k
  let P := band X a (1/2); let Q := band X (a/5) (a/4)
  have hx₁ : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hsmall : 4*ε < (∑ p ∈ P,Sec8.pw p) * (m*(1/10)) := by
    dsimp [ε]; calc
      _ = ν'*(m*(1/10)) := by ring
      _ < _ := mul_lt_mul_of_pos_right ((min_le_right ν _).trans_lt
        (by norm_num : 1/160 < (1/3:ℝ)) |>.trans_le hmass.1) (by positivity)
  have hc := Sec8.dominant_center cat (fun w p => ((w p).val:ℤ)) S T (slab X B) P Q
    (microWeight X k) (W (root X)) fst snd A hroom (by omega) (by norm_num) (by norm_num) hm hcat hw hprob.le hT
    (fun d hd => by
      obtain ⟨hpos,hle⟩ := D_pos_le (s:=root X) hx₁ (hT hd)
      exact ⟨hpos,by exact_mod_cast (show (d:ℝ)≤X from hle)⟩)
    (fun d hd => by
      obtain ⟨j,hj,h⟩ := hfit d hd
      refine ⟨j,hj,?_⟩; rw [Sec8.mass_eq_sum_filter]
      apply le_trans (h.trans (raw_le_sum_microWeight (lt_of_lt_of_le (by norm_num) hl) hC _))
      apply sum_le_sum_of_subset_of_nonneg
      · intro s' hs'; obtain ⟨hs',hrep⟩ := mem_filter.mp hs'
        exact mem_filter.mpr ⟨hs',(Sec8.quotFit_val_iff j (mem_microSet.mp hs').1).2 hrep⟩
      · intro p _ _; exact microWeight_nonneg X k p)
    (fun _ _ => W_nonneg (s:=root X) (Nat.cast_nonneg X) _) (fun _ hd => weight_bound (by omega)
      hroom.log_one_lt hB ht.1 (hT hd)) (hbad.trans_eq (mul_div_assoc ..).symm)
    (fun p hp => ⟨(mem_band.mp hp).1,(rpow_le_rpow_of_exponent_le hx₁ (show a/5 ≤ a by linarith)).trans (mem_band.mp hp).2.1⟩)
    (fun q hq => ⟨(mem_band.mp hq).1,(mem_band.mp hq).2.1⟩) hmass.2.1
    (fun p hp q hq => by rw [Sec8.mass_eq_sum_filter]; exact hpairs p hp q hq)
    (fun d _ _ _ => pair_factors d) hsmall
  obtain ⟨u,v,hv,hg,hd,hn,hoff⟩ := Sec8.original_markers hc hlab
  rw [hrecover] at hoff
  let ok (p : ℕ) := (p:ℤ) ∣ (v:ℤ)*r p-u
  have hb : ∑ p ∈ P.filter (fun p => ¬ok p), (1:ℝ)/p ≤ 1/160 := hoff.trans (min_le_right _ _)
  have hboth := hmarkers ok hb
  exact ⟨u,v,hv,hg,height_of_scales (by omega) hv hz hh2 hd hn,hoff.trans (min_le_left _ _),hboth⟩
end
end Pass31.Macro14
