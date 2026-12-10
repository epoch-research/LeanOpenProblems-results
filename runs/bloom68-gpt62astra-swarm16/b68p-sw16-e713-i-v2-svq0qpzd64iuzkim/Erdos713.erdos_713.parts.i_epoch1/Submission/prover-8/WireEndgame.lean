import Submission.WireFinTransport
import Submission.WireC4

/-!
# The analytic endpoints for the star-wire construction

Uses the char-two dyadic construction and the additive edge-detour inequality
for the *same graph*. It remains for the combinatorial arguments to establish
cheapness of `L` and obstruction to near saturation for `H` off the dyadic peaks.
-/

namespace Erdos713.WireEndgame

open WireGraph SimpleGraph Finset Filter Asymptotics
open scoped Classical Topology

noncomputable section

/-- Twice the edge count per cubic side length at square orders. -/
def profile (f : ℕ → ℕ) (q : ℕ) : ℝ := 2 * (f (q^2) : ℝ) / (q:ℝ)^3

abbrev exH (n : ℕ) := extremalNumber n H
abbrev exL (n : ℕ) := extremalNumber n L
abbrev exBoth (n : ℕ) := EdgeDetour.pairEx n (cycleGraph 4) H

/-- The extremum over the actual ordinary pair is attained even at small orders. -/
theorem attained (n : ℕ) : ∃ G : SimpleGraph (Fin n),
    (cycleGraph 4).Free G ∧ H.Free G ∧ G.edgeFinset.card = exBoth n := by
  let b := univ.filter fun G : SimpleGraph (Fin n) => (cycleGraph 4).Free G ∧ H.Free G
  have hC : cycleGraph 4 ≠ ⊥ := by
    intro h
    have e : (cycleGraph 4).Adj 0 1 := by decide
    rw [h] at e
    exact e
  have hH : H ≠ ⊥ := by
    intro h
    have e := H_first
    rw [h] at e
    exact e
  have hb : b.Nonempty := ⟨⊥, mem_filter.mpr ⟨mem_univ _,free_bot hC,free_bot hH⟩⟩
  obtain ⟨G,hG,he⟩ := exists_mem_eq_sup b hb (fun G => #G.edgeFinset)
  exact ⟨G,(mem_filter.mp hG).2.1,(mem_filter.mp hG).2.2,he.symm⟩

/-- Pointwise Reiman bound for the square-free residual extremum. -/
theorem pair_upper (q : ℕ) : 2 * exBoth (q^2) ≤ q^3 + q^2 := by
  obtain ⟨G,hC,-,he⟩ := attained (q^2)
  rw [←he]
  exact WireC4.square_upper q G hC

theorem profile_pair_upper {q : ℕ} (hq : 0 < q) : profile exBoth q ≤ 1 + 1/(q:ℝ) := by
  have hb : (2:ℝ) * exBoth (q^2) ≤ (q:ℝ)^3 + (q:ℝ)^2 := by exact_mod_cast pair_upper q
  have hp : 0 < (q:ℝ) := by positivity
  apply (div_le_iff₀ (by positivity : 0 < (q:ℝ)^3)).mpr
  calc
    _ ≤ _ := hb
    _ = _ := by field_simp

theorem profile_detour (q : ℕ) : profile exH q ≤ profile exBoth q + 16 * profile exL q := by
  have h : (exH (q^2):ℝ) ≤ (exBoth (q^2):ℝ) + 16 * exL (q^2) := by
    exact_mod_cast ex_H_le_pair_add (q^2)
  simp only [profile, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

theorem profile_dyadic_lower (k : ℕ) : 1 - 1/((2^k:ℕ):ℝ) ≤ profile exH (2^k) := by
  let q := 2^k
  have hp : 1 ≤ q := Nat.one_le_pow k 2 (by decide)
  have hq : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have hl : q^2*(q-1) ≤ 2*exH (q^2) := lower k
  have h : (q:ℝ)^2 * ((q:ℝ)-1) ≤ 2*(exH (q^2):ℝ) := by
    have hc := Nat.cast_le (α:=ℝ).mpr hl
    simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_sub hp, Nat.cast_one, Nat.cast_ofNat] using hc
  change 1 - 1/(q:ℝ) ≤ 2 * (exH (q^2):ℝ)/(q:ℝ)^3
  apply (le_div_iff₀ (by positivity)).mpr
  calc
    _ = (q:ℝ)^2*((q:ℝ)-1) := by field_simp
    _ ≤ _ := h

private theorem inv_tendsto : Tendsto (fun q:ℕ => 1/(q:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop

private theorem dyad_tendsto : Tendsto (fun k:ℕ => (2:ℕ)^k) atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by decide)

theorem tendsto_dyadic (hc : Tendsto (profile exL) atTop (𝓝 0)) :
    Tendsto (fun k:ℕ => profile exH (2^k)) atTop (𝓝 1) := by
  have hi := inv_tendsto.comp dyad_tendsto
  have hl := hc.comp dyad_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ ?_ profile_dyadic_lower ?_
    (h := fun k => 1 + 1/((2^k:ℕ):ℝ) + 16*profile exL (2^k))
  · convert! (tendsto_const_nhds (x:=(1:ℝ))).sub hi using 1; simp
  · convert! ((tendsto_const_nhds (x:=(1:ℝ))).add hi).add (hl.const_mul 16) using 1; simp
  · intro k
    have h := profile_pair_upper (q:=2^k) (by positivity)
    linarith [profile_detour (2^k)]

/-- Writing the putative power law on square orders and dividing by the cubic scale. -/
theorem equiv_power {f : ℕ → ℕ} {a c : ℝ}
    (h : (fun n : ℕ => (f n:ℝ)) ~[atTop] (fun n => c*(n:ℝ)^a)) :
    profile f ~[atTop] (fun q:ℕ => (2*c)*(q:ℝ)^(2*a-3)) := by
  have hs := h.comp_tendsto (tendsto_pow_atTop (by decide : (2:ℕ) ≠ 0))
  have he := ((IsEquivalent.refl (u:=fun _:ℕ => (2:ℝ))).mul hs).div
    (IsEquivalent.refl (u:=fun q:ℕ => (q:ℝ)^3))
  refine he.trans (EventuallyEq.isEquivalent ?_)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
  have hp : 0 < (q:ℝ) := by positivity
  change 2*(c*(((q^2:ℕ):ℝ))^a)/(q:ℝ)^3 = _
  rw [Nat.cast_pow, Real.rpow_sub hp, Real.rpow_mul hp.le, Real.rpow_two]
  norm_num
  ring

/-- Under a positive power law on all orders, its dyadic limit determines both parameters. -/
theorem power_parameters {f : ℕ → ℕ} {a c : ℝ} (hc : 0 < c)
    (h : (fun n : ℕ => (f n:ℝ)) ~[atTop] (fun n => c*(n:ℝ)^a))
    (hd : Tendsto (fun k:ℕ => profile f (2^k)) atTop (𝓝 1)) : a = 3/2 ∧ c = 1/2 := by
  have hlim := ((equiv_power h).comp_tendsto dyad_tendsto).tendsto_nhds hd
  have hq : Tendsto (fun k:ℕ => ((2^k:ℕ):ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp dyad_tendsto
  have hz : 2*a-3=0 := by
    rcases lt_trichotomy (2*a-3) 0 with hl|he|hg
    · have ht := ((tendsto_rpow_neg_atTop (show 0 < -(2*a-3) by linarith)).comp hq).const_mul (2*c)
      have h0 : Tendsto ((fun q:ℕ => (2*c)*(q:ℝ)^(2*a-3)) ∘ (fun k:ℕ => (2:ℕ)^k)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using ht
      exact absurd (tendsto_nhds_unique hlim h0) (by norm_num)
    · exact he
    · have ht := ((tendsto_rpow_atTop hg).comp hq).const_mul_atTop (show 0 < 2*c by positivity)
      exact (not_tendsto_nhds_of_tendsto_atTop ht 1 hlim).elim
  have hh : Tendsto (fun _:ℕ => 2*c) atTop (𝓝 1) := by
    simpa [Function.comp_def,hz] using hlim
  have := tendsto_nhds_unique hh (tendsto_const_nhds (x:=2*c))
  constructor <;> linarith

/-- A power law whose exponent is below the cubic square-scale gives negligible mass. -/
theorem cheap_of_small_power {f : ℕ → ℕ} {a c:ℝ} (ha : a < 3/2)
    (h : (fun n : ℕ => (f n:ℝ)) ~[atTop] (fun n => c*(n:ℝ)^a)) : Tendsto (profile f) atTop (𝓝 0) := by
  apply (equiv_power h).symm.tendsto_nhds
  have ht := ((tendsto_rpow_neg_atTop (show 0 < -(2*a-3) by linarith)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (2*c)
  simpa [Function.comp_def] using ht

/-- General conversion from little-o at arbitrary orders to cubic normalization at squares. -/
theorem cheap_of_ratio {f : ℕ → ℕ}
    (h : Tendsto (fun n:ℕ => (f n:ℝ)/(n:ℝ)^(3/2:ℝ)) atTop (𝓝 0)) : Tendsto (profile f) atTop (𝓝 0) := by
  have ht := (h.comp (tendsto_pow_atTop (α:=ℕ) (n:=2) (by decide))).const_mul 2
  have eqn (q:ℕ) : ((((q^2:ℕ):ℝ))^(3/2:ℝ)) = (q:ℝ)^3 := by
    rw [Nat.cast_pow, ← Real.rpow_two, ← Real.rpow_mul (by positivity)]
    norm_num
  unfold profile
  simpa only [Function.comp_apply, eqn, mul_zero, ←mul_div_assoc] using ht

/-- All square orders are sharp if the singleton obeys a positive power law and `L` is cheap. -/
theorem pair_sharp {a c:ℝ} (hc : 0 < c)
    (h : (fun n : ℕ => (exH n:ℝ)) ~[atTop] (fun n => c*(n:ℝ)^a))
    (hl : Tendsto (profile exL) atTop (𝓝 0)) : Tendsto (profile exBoth) atTop (𝓝 1) := by
  obtain ⟨rfl,rfl⟩ := power_parameters hc h (tendsto_dyadic hl)
  have hLim : Tendsto (profile exH) atTop (𝓝 1) := by
    apply (equiv_power h).symm.tendsto_nhds
    norm_num
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun q => profile exH q-16*profile exL q)
    (h:=fun q => 1+1/(q:ℝ)) ?_ ?_ ?_ ?_
  · simpa using hLim.sub (hl.const_mul 16)
  · simpa using (tendsto_const_nhds (x:=(1:ℝ))).add inv_tendsto
  · exact Eventually.of_forall fun q => by linarith [profile_detour q]
  · exact (eventually_gt_atTop (0:ℕ)).mono fun q hq => profile_pair_upper hq

/-- The literal universal assertion, abstracted over a normalized profile `f`. -/
def Law (f : ℕ → ℕ) : Prop := ∃ a c : ℝ, a ∈ Set.Ico 1 2 ∧ 0 < c ∧
  (fun n:ℕ => (f n:ℝ)) ~[atTop] (fun n => c*(n:ℝ)^a)

def UniversalLaw : Prop := ∀ (q : ℕ) (G : SimpleGraph (Fin q)),
  G.IsBipartite → 2 ≤ G.edgeFinset.card → Law (fun n => extremalNumber n G)

theorem law_H (h : UniversalLaw) : Law exH := by
  exact (congrArg Law (funext ex_HFin)).mp (h _ HFin bip_HFin two_edges_HFin)

theorem law_L (h : UniversalLaw) : Law exL := at_L_of_fin (P:=Law) h

/-- A sequence of ordinary pair-free hosts sharply attaining the square-free scale. -/
def SharpSequence (Q : ℕ → ℕ) : Prop := ∃ G : ∀ k, SimpleGraph (Fin ((Q k)^2)),
  (∀ k, (cycleGraph 4).Free (G k) ∧ H.Free (G k)) ∧
  Tendsto (fun k:ℕ => 2*((G k).edgeFinset.card:ℝ)/(Q k:ℝ)^3) atTop (𝓝 1)

/-- Select actual extremizers at every requested order. -/
theorem sharp_sequence {Q : ℕ → ℕ} (hQ : Tendsto Q atTop atTop)
    (h : Tendsto (profile exBoth) atTop (𝓝 1)) : SharpSequence Q := by
  choose G hC hH he using fun k => attained ((Q k)^2)
  exact ⟨G,fun k => ⟨hC k,hH k⟩,by simpa only [he,Function.comp_def, profile] using (h.comp hQ)⟩

/-- Main endpoint. Only inexpensive `L` and geometric exclusion at ONE diverging
sequence of side lengths are needed for the exact singleton negation. -/
theorem disproof_of_transfer {Q : ℕ → ℕ} (hQ : Tendsto Q atTop atTop)
    (hcheap : Law exL → Tendsto (profile exL) atTop (𝓝 0))
    (hgeom : ¬ SharpSequence Q) : ¬ UniversalLaw := by
  intro h
  obtain ⟨_,_,_,hc,hH⟩ := law_H h
  exact hgeom (sharp_sequence hQ (pair_sharp hc hH (hcheap (law_L h))))

/-- Variant accepting the all-host little-o estimate. -/
theorem disproof_of_littleO {Q : ℕ → ℕ} (hQ : Tendsto Q atTop atTop)
    (hcheap : (fun n:ℕ => (extremalNumber n L : ℝ)) =o[atTop] (fun n:ℕ => (n:ℝ)^(3/2:ℝ)))
    (hgeom : ¬ SharpSequence Q) : ¬ UniversalLaw :=
  disproof_of_transfer hQ (fun _ => cheap_of_ratio hcheap.tendsto_div_nhds_zero) hgeom

/-- Variant where cheapness was proved by using the conjecture on `L` itself. -/
theorem disproof_of_exponents {Q : ℕ → ℕ} (hQ : Tendsto Q atTop atTop)
    (hcheap : ∀ a c:ℝ, a ∈ Set.Ico 1 2 → 0 < c →
      (fun n:ℕ => (extremalNumber n L:ℝ)) ~[atTop] (fun n => c*(n:ℝ)^a) → a < 3/2)
    (hgeom : ¬ SharpSequence Q) : ¬ UniversalLaw := by
  apply disproof_of_transfer hQ _ hgeom
  rintro ⟨a,c,ha,hc,h⟩
  exact cheap_of_small_power (hcheap a c ha hc h) h

/-- Finite-gap to sequence-exclusion adapter; allows throwing away all small orders. -/
theorem noSharp_of_gap {Q : ℕ → ℕ} {b : ℝ} (hb : b < 1)
    (hu : ∀ᶠ k:ℕ in atTop, ∀ G : SimpleGraph (Fin ((Q k)^2)),
      (cycleGraph 4).Free G → H.Free G → 2*(G.edgeFinset.card:ℝ)/(Q k:ℝ)^3 ≤ b) : ¬ SharpSequence Q := by
  rintro ⟨G,hF,ht⟩
  exact (not_le_of_gt hb) (le_of_tendsto ht (hu.mono (fun k hk => hk (G k) (hF k).1 (hF k).2)))

/-- Lacunary orders used by the anti-Fano rigidity estimate. -/
def off (k:ℕ) : ℕ := 3*2^(k+200)

theorem off_tendsto : Tendsto off atTop atTop :=
  (dyad_tendsto.comp (tendsto_add_atTop_nat 200)).const_mul_atTop' (by decide : 0 < (3:ℕ))

/-- Drop-in final theorem, with positive constants and real exponent exactly as in Spec. -/
theorem starwire_endgame
    (hcheap : (fun n:ℕ => (extremalNumber n L : ℝ)) =o[atTop] (fun n:ℕ => (n:ℝ)^(3/2:ℝ)))
    (hgeom : ¬ SharpSequence off) : ¬ (∀ (q:ℕ) (G:SimpleGraph (Fin q)), G.IsBipartite →
      2 ≤ G.edgeFinset.card → ∃ a c : ℝ, a ∈ Set.Ico 1 2 ∧ 0 < c ∧
      (fun n:ℕ => (extremalNumber n G:ℝ)) ~[atTop] (fun n => c*(n:ℝ)^a)) :=
  disproof_of_littleO off_tendsto hcheap hgeom

end
end Erdos713.WireEndgame
