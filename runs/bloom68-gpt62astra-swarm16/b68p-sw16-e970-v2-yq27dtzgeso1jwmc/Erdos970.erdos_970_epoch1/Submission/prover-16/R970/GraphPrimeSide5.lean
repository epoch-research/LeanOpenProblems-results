import Submission.R970.GraphWindow5

/-! # Prime columns in the small rational-source alternative

A cofactor may be signed; primality concerns the positive slope `P` only.
The output counts terminal primes on their original residue tests, not prime
classes with adversarial phases re-randomized or a total of repeated hits.
-/
namespace Erdos970.GraphPrimeSide5
open Finset Filter GraphEuler5 GraphCylinder5 GraphWindow5
noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Aligned (a : ℤ) (b : ℕ) (c : ℕ → ℕ) (p : ℕ) : Prop :=
  (b : ZMod p) * (c p : ZMod p) = (a : ZMod p)

/-- The cofactor omits every aligned inner divisor, regardless of the sign of `m`. -/
abbrev Avoids (a : ℤ) (b : ℕ) (c : ℕ → ℕ) (I : Finset ℕ) (m : ℤ) : Prop :=
  ∀ p ∈ I, Aligned a b c p → ¬ (p:ℤ) ∣ m

/-- Exactly one of the two mark mechanisms is needed. -/
abbrev MarkCase (a : ℤ) (b : ℕ) (c : ℕ → ℕ) (E : Finset ℕ) (m : ℤ) : Prop :=
  (∃ p ∈ E, Aligned a b c p ∧ (p:ℤ) ∣ m) ∨ tau185/3 ≤ mass (unaligned a b (phase c) E)

/-- Actual integral slopes satisfying all the original tests, each counted once. -/
def primeBag (Pr I E : Finset ℕ) (a : ℤ) (b : ℕ) (c : ℕ → ℕ) (m : ℤ) : Finset ℕ :=
  Pr.filter (fun P => baseOK a b m P ∧ (∀ p ∈ I, ¬ hits a b c m P p) ∧ ∃ p ∈ E, hits a b c m P p)

@[simp] theorem mem_primeBag {Pr I E : Finset ℕ} {a m : ℤ} {b P : ℕ} {c : ℕ → ℕ} :
    P ∈ primeBag Pr I E a b c m ↔ P ∈ Pr ∧ baseOK a b m P ∧
      (∀ p ∈ I, ¬ hits a b c m P p) ∧ ∃ p ∈ E, hits a b c m P p := mem_filter

/-- The full `bp` hit always implies this weaker identity at `p`. The reverse
implication would generally be false at primes dividing `b`. -/
theorem hit_eq {a m : ℤ} {b p P : ℕ} {c : ℕ → ℕ} (h : hits a b c m P p) :
    (b:ZMod p)*(c p:ZMod p) = (a:ZMod p)+(m:ZMod p)*(P:ZMod p) := by
  have hd := dvd_trans (dvd_mul_left (p:ℤ) (b:ℤ)) h
  have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
  push_cast at hz
  exact (sub_eq_zero.mp hz).symm

theorem aligned_iff_dvd_of_hit {a m : ℤ} {b p P : ℕ} {c : ℕ → ℕ}
    (hp : p.Prime) (hnt : ¬p ∣ P) (h : hits a b c m P p) : Aligned a b c p ↔ (p:ℤ) ∣ m := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : (P:ZMod p) ≠ 0 := fun he => hnt ((ZMod.natCast_eq_zero_iff ..).mp he)
  unfold Aligned
  rw [hit_eq h,add_eq_left,mul_eq_zero,or_iff_left hP,ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- Inactive inner coordinates cannot physically hit any of the admitted slopes. -/
theorem active_of_hit {a m : ℤ} {b p P : ℕ} {c : ℕ → ℕ}
    (hp : p.Prime) (hnt : ¬p ∣ P) (ha : Aligned a b c p → ¬ (p:ℤ) ∣ m)
    (h : hits a b c m P p) : ActiveAt a b m (phase c) p := by
  by_cases hb : p ∣ b
  · exact Or.inl hb
  have hv := aligned_iff_dvd_of_hit hp hnt h
  have hm : ¬ (p:ℤ) ∣ m := fun hd => ha (hv.mpr hd) hd
  exact Or.inr ⟨fun hbm => hm (Int.natCast_dvd.mpr ((hp.dvd_mul.mp hbm).resolve_left hb)),
    fun hA => hm (hv.mp hA)⟩

/-- Every base prime already hits an aligned mark which divides the cofactor. -/
theorem hits_of_aligned_dvd {a m : ℤ} {b p P : ℕ} {c : ℕ → ℕ} (ha : a.natAbs.Coprime b)
    (hp : p.Prime) (hbase : baseOK a b m P) (hA : Aligned a b c p) (hm : (p:ℤ) ∣ m) :
    hits a b c m P p := by
  have hb : ¬p ∣ b := fun hd => unaligned_of_dvd (r:=phase c) ha hp hd hA
  apply ((hp.coprime_iff_not_dvd.mpr hb).symm.isCoprime).mul_dvd
  · apply dvd_sub _ (dvd_mul_right ..); simpa only [baseOK,add_comm] using hbase
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [(ZMod.intCast_zmod_eq_zero_iff_dvd m p).mpr hm,zero_mul,add_zero,hA,sub_self]

private theorem avoids_of_disjoint {a m : ℤ} {b P : ℕ} {c : ℕ → ℕ} {I S : Finset ℕ}
    (hp : ∀p∈I, p.Prime) (hn : ∀p∈I, ¬p∣P) (ha : Avoids a b c I m)
    (hs : active a b m (phase c) I ⊆ S)
    (hm : Disjoint (active a b m (phase c) I) (labels S a b c m P)) : ∀ p ∈ I, ¬ hits a b c m P p := by
  intro p hi hh
  have hv := mem_active.mpr ⟨hi,active_of_hit (hp p hi) (hn p hi) (ha p hi) hh⟩
  exact disjoint_left.mp hm hv (mem_filter.mpr ⟨hs hv,hh⟩)

private theorem marked_le {Pr I E G : Finset ℕ} {a m : ℤ} {b : ℕ} {c : ℕ → ℕ}
    (hp : ∀p∈I, p.Prime) (hn : ∀P∈Pr, ∀p∈I, ¬p∣P) (ha : Avoids a b c I m) (hg : G ⊆ E) :
    let F := active a b m (phase c) I
    Fundamental.weighted (baseBag Pr a b m) (fun _ => 1) (labels (F∪G) a b c m)
      (Fundamental.marked F G) ≤ ((primeBag Pr I E a b c m).card : ℝ) := by
  dsimp only
  simp only [Fundamental.weighted,Fundamental.marked,one_mul,sum_boole]
  apply Nat.cast_le.mpr (card_le_card _)
  intro P h
  obtain ⟨hB, hmiss, hhit⟩ := mem_filter.mp h
  obtain ⟨hPr,hbase⟩ := mem_filter.mp hB
  obtain ⟨p,hg',hh⟩ := not_disjoint_iff.mp hhit
  exact mem_primeBag.mpr ⟨hPr,hbase,avoids_of_disjoint hp (hn P hPr) ha subset_union_left hmiss,
    p,hg hg',(mem_filter.mp hh).2⟩

private theorem misses_le {Pr I E : Finset ℕ} {a m : ℤ} {b : ℕ} {c : ℕ → ℕ}
    (ha : a.natAbs.Coprime b) (hp : ∀p∈I, p.Prime) (he : ∀p∈E, p.Prime)
    (hn : ∀P∈Pr, ∀p∈I, ¬p∣P) (hav : Avoids a b c I m)
    (htrig : ∃ p ∈ E, Aligned a b c p ∧ (p:ℤ) ∣ m) :
    let F := active a b m (phase c) I
    Fundamental.weighted (baseBag Pr a b m) (fun _ => 1) (labels F a b c m)
      (Fundamental.misses F) ≤ ((primeBag Pr I E a b c m).card : ℝ) := by
  dsimp only
  simp only [Fundamental.weighted,Fundamental.misses,one_mul,sum_boole]
  apply Nat.cast_le.mpr (card_le_card _)
  intro P h
  obtain ⟨hB,hmiss⟩ := mem_filter.mp h
  obtain ⟨hPr,hbase⟩ := mem_filter.mp hB
  obtain ⟨p,hp',hA,hd⟩ := htrig
  exact mem_primeBag.mpr ⟨hPr,hbase,avoids_of_disjoint hp (hn P hPr) hav (subset_refl _) hmiss,
    p,hp',hits_of_aligned_dvd ha (he p hp') hbase hA hd⟩

/-- Physical prime lower bound, in either mark regime. The single exponent `J`
for the absolute mixed-sieve level is chosen **before** the height exponent `K`
(and before all the phases, heights and bags). `total` may be the PNT integral
on an arbitrarily short slice; the AP error is absolute. -/
theorem exists_primeBag_lower :
    ∃ J : ℕ, ∀ K : ℕ, ∀ᶠ Q : ℝ in atTop,
      ∀ {a m : ℤ} {b : ℕ} {c : ℕ → ℕ} {Pr I E : Finset ℕ} {total err : ℝ},
      0 < b → m ≠ 0 → a.natAbs.Coprime b → m.natAbs.Coprime b → TwoOK a b m (phase c) →
      (bm b m : ℝ) ≤ Q^(2*K+2) → (∀p∈I, p.Prime ∧ (p:ℝ) ≤ (2*Q)^(1/3:ℝ)) →
      (∀p∈E, p.Prime ∧ InMarkWindow Q p) → (∀P∈Pr, ∀p∈I, ¬p∣P) →
      Avoids a b c I m → MarkCase a b c E m → 0 ≤ total → 0 ≤ err →
      UnitBound Pr b (F299.level Q J) total err →
      total / b.totient * ((1/1000 : ℝ) * V (unaligned a b (phase c) I)) -
        2*(F299.level Q J : ℝ)*err ≤ ((primeBag Pr I E a b c m).card : ℝ) := by
  obtain ⟨J,hJ⟩ := FundamentalUnits.fundamental (1/1000) (by norm_num)
  refine ⟨J, fun K => ?_⟩
  filter_upwards [eventually_f185_margin K, eventually_ge_atTop (256 : ℝ),
    (tendsto_rpow_atTop (by norm_num : 0 < (2/5 : ℝ))).eventually_ge_atTop 2] with Q hmargin hQ hz
  intro a m b c Pr I E total err hb hm ha hmc h₂ hsize hI hE hsep hav hcase ht herr hunit
  let F := active a b m (phase c) I
  let z := ⌊Q^(2/5 : ℝ)⌋₊
  let EU := unaligned a b (phase c) E
  let G := remaining b m EU
  have hz' : 2 ≤ z := Nat.le_floor (by exact_mod_cast hz)
  have hzF (p : ℕ) (hp : p ∈ F) : p.Prime ∧ p ≤ z := by
    obtain ⟨hpr,hbnd⟩ := hI p (mem_active.mp hp).1
    exact ⟨hpr,Nat.le_floor (hbnd.trans ((inner_le_mark_cutoff hQ).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))))⟩
  have hdF := active_admissible h₂ fun p hp => (hI p hp).1
  obtain ⟨B⟩ := hJ z hz' F hzF (den b) hdF
  have hX : 0 ≤ total / (b.totient:ℝ) := by positivity
  have hforced (S : Finset ℕ) (hS : ∀p∈S, ActiveAt a b m (phase c) p) :=
    forced_discrepancy Pr S c hb ha hmc hS (D:=F299.level Q J) (mass:=total) (err:=err)
      (fun d hd _ hD => hunit d hd hD)
  have hw : ∀i ∈ baseBag Pr a b m, (0:ℝ) ≤ (fun _ : ℕ => (1:ℝ)) i := fun _ _ => zero_le_one
  rcases hcase with htrig | hmass
  · have hv := inner_survival ha h₂ fun p hp => (hI p hp).1
    have hpos : 0 ≤ V (unaligned a b (phase c) I) := (V_pos fun p hp => (hI p (mem_unaligned.mp hp).1).1).le
    have hlo := (B.transfer hw hX herr (hforced F fun _ hp => (mem_active.mp hp).2)).1
    have hn := misses_le ha (fun p hp => (hI p hp).1) (fun p hp => (hE p hp).1) hsep hav htrig
    have hg : (1/1000 : ℝ)*V (unaligned a b (phase c) I) ≤ (1-1/1000)*V' b F := by
      linarith only [hv,hpos]
    change total / ↑b.totient * ((1-1/1000)*V' b F) - ↑(F299.level Q J)*err ≤ _ at hlo
    exact (by linarith only [mul_le_mul_of_nonneg_left hg hX,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) (F299.level Q J)) herr] : _ ≤ _).trans (hlo.trans hn)
  · have hEU : ∀p∈EU, p.Prime ∧ InMarkWindow Q p ∧ Unaligned a b (phase c) p := fun p hp =>
      ⟨(hE p (mem_unaligned.mp hp).1).1,(hE p (mem_unaligned.mp hp).1).2,(mem_unaligned.mp hp).2⟩
    have hd := active_remaining_admissible h₂ (fun p hp => (hI p hp).1)
      (fun p hp => (hEU p hp).1) (fun p hp => (hEU p hp).2.2)
    have hp (p : ℕ) (h : p ∈ F∪G) : p.Prime ∧ p ≤ z := by
      rcases mem_union.mp h with hf | hg
      · exact hzF p hf
      · obtain ⟨hpr,hh,_⟩ := hEU p (mem_remaining.mp hg).1
        exact ⟨hpr, Nat.le_floor hh.2⟩
    obtain ⟨U⟩ := hJ z hz' (F∪G) hp (den b) hd
    have hS (p : ℕ) (h : p ∈ F∪G) : ActiveAt a b m (phase c) p := by
      rcases mem_union.mp h with hf | hg
      · exact (mem_active.mp hf).2
      · exact Or.inr ⟨(mem_remaining.mp hg).2, (hEU p (mem_remaining.mp hg).1).2.2⟩
    have hg := hmargin hb hm ha h₂ hsize hI hEU hmass
    have hlo := B.transfer_marked U hw hX herr (hforced _ hS)
    have hn := marked_le (fun p hp => (hI p hp).1) hsep hav (G:=G) (E:=E)
      (fun _ hp => (mem_unaligned.mp (mem_remaining.mp hp).1).1)
    exact (sub_le_sub_right (mul_le_mul_of_nonneg_left hg hX) _).trans (hlo.trans hn)

/-- Single-row lower in the form for balancing against the signed cofactor
lengths. Include every interior prime, and no prime outside the closed slice;
either, both or neither of the endpoints may be used. -/
def RowAt (K : ℕ) (B R Q : ℝ) : Prop :=
  ∀ {a m : ℤ} {b : ℕ} {c : ℕ → ℕ} {Pr I E : Finset ℕ} {u v : ℝ},
    0 < b → m ≠ 0 → a.natAbs.Coprime b → m.natAbs.Coprime b → TwoOK a b m (phase c) →
    (bm b m : ℝ) ≤ Q^(2*K+2) → (∀p∈I, p.Prime ∧ (p:ℝ) ≤ (2*Q)^(1/3:ℝ)) →
    (∀p∈E, p.Prime ∧ InMarkWindow Q p) → Avoids a b c I m → MarkCase a b c E m →
    R ≤ u → u ≤ v → v ≤ 2*R → (∀p : ℕ, p.Prime → u < (p:ℝ) → (p:ℝ) < v → p ∈ Pr) →
    (∀p∈Pr, p.Prime ∧ u ≤ (p:ℝ) ∧ (p:ℝ) ≤ v) →
    (1/2000 : ℝ)*(v-u)*V (unaligned a b (phase c) I) / (b.totient * Real.log R) -
      R/(Real.log R)^B ≤ ((primeBag Pr I E a b c m).card : ℝ)

private theorem eventually_inner_lt_radius (A : ℝ) : ∀ᶠ R : ℝ in atTop, ∀ Q : ℝ,
    1 ≤ Q → Q ≤ (Real.log R)^A → (2*Q)^(1/3 : ℝ) < R := by
  filter_upwards [(isLittleO_log_rpow_rpow_atTop A (by norm_num : 0 < (1 : ℝ))).bound
    (by norm_num : (0 : ℝ) < 1/4), eventually_gt_atTop (1:ℝ)] with R h hR
  have hp := Real.rpow_pos_of_pos (Real.log_pos hR) A
  simp only [Real.rpow_one, Real.norm_eq_abs, abs_of_pos hp, abs_of_pos (zero_lt_one.trans hR)] at h
  intro Q hQ hQR
  exact (Real.rpow_le_self_of_one_le (by linarith : 1 ≤ 2*Q) (by norm_num)).trans_lt (by linarith)

private theorem balance_main {len φ R VU total : ℝ} (hR : 2 ≤ R) (hφ : 0 < φ) (hV : 0 ≤ VU)
    (hlen : 0 ≤ len) (htot : len / Real.log (2*R) ≤ total) :
    (1/2000 : ℝ)*len*VU / (φ*Real.log R) ≤ total/φ * ((1/1000)*VU) := by
  have hL : 0 < Real.log R := Real.log_pos (by linarith)
  have hden : 0 < Real.log (2*R) := Real.log_pos (by linarith)
  have h2 : Real.log (2*R) ≤ 2*Real.log R := by
    rw [Real.log_mul (by norm_num) (by linarith)]
    linarith only [Real.log_le_log (by norm_num : (0:ℝ)<2) hR]
  calc
    _ = len / (2*Real.log R) / φ * ((1/1000)*VU) := by ring
    _ ≤ total / φ * ((1/1000)*VU) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_left hlen hden h2).trans htot) hφ.le

/-- Uniform real-window row theorem. Only the dyadic Siegel–Walfisz theorem is
needed. No exponent depends on the selected graph or the signs of its cofactors;
the constant `1/2000` does not depend on even the fixed exponents `A,K,B`.
The size bound on `b*|m|` already suffices to control the base modulus. -/
theorem prime_rows (sw : DyadicSW) (K : ℕ) :
    ∃ Q₀ : ℝ, ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B → ∀ᶠ R : ℝ in atTop, ∀ Q : ℝ,
      Q₀ ≤ Q → Q ≤ (Real.log R)^A → RowAt K B R Q := by
  obtain ⟨J,hJ⟩ := exists_primeBag_lower
  obtain ⟨Q₁,hQ₁⟩ := (hJ K).exists_forall_of_atTop
  refine ⟨max Q₁ 1, fun {A B} hA hB => ?_⟩
  filter_upwards [eventually_window sw J hA (show 0 ≤ ((2*K+2:ℕ):ℝ) by positivity) hB,
    eventually_ge_atTop (2:ℝ), eventually_inner_lt_radius A] with R hwin hR hsmall
  intro Q hlo hQA
  have hQ := (le_max_right Q₁ 1).trans hlo
  intro a m b c Pr I E u v hb hm ha hmc h₂ hsize hI hE hav hcase hRu huv hvR hopen hclosed
  have hbQ : (b:ℝ) ≤ Q^((2*K+2:ℕ):ℝ) := by
    rw [Real.rpow_natCast]
    exact (Nat.cast_le.mpr (Nat.le_mul_of_pos_right b (Int.natAbs_pos.mpr hm))).trans hsize
  have w := hwin (zero_le_one.trans hQ) hQA hb hbQ hRu huv hvR
  have hunit := w.ioc.of_endpoints (sameOffEndpoints_of_between (by linarith) hopen hclosed)
  have hsep : ∀ P∈Pr, ∀p∈I, ¬p∣P := by
    intro P hP p hp hd
    obtain ⟨hp',hle⟩ := hI p hp
    obtain ⟨hP',huP,_⟩ := hclosed P hP
    obtain rfl := (Nat.prime_dvd_prime_iff_eq hp' hP').mp hd
    exact (hle.trans_lt (hsmall Q hQ hQA)).not_ge (hRu.trans huP)
  have hlo' := @hQ₁ Q ((le_max_left Q₁ 1).trans hlo) a m b c Pr I E _ _ hb hm ha hmc h₂ hsize hI hE hsep hav hcase
    w.mass_nonneg (by linarith only [w.err_nonneg]) hunit
  have hm' := balance_main hR (Nat.cast_pos.mpr (Nat.totient_pos.mpr hb))
    (V_pos (S:=unaligned a b (phase c) I) fun p hp => (hI p (mem_unaligned.mp hp).1).1).le
    (sub_nonneg.mpr huv) w.mass_lower
  exact (sub_le_sub hm' w.weighted).trans hlo'

end
end Erdos970.GraphPrimeSide5
