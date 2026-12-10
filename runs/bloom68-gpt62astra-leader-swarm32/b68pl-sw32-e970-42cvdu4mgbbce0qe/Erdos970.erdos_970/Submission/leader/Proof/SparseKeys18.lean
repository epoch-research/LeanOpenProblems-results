import Submission.Proof.SparseArc18
import Submission.Proof.TicketCat15
import Submission.Proof.TicketFund15

/-! The true sparse probe on a prime wheel. A ticket and bin budget are gates of
the test itself; unoccupied hypothetical neighboring lengths need not be affordable. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.SparseKeys18
open Brun18.DelMeso Keys Finset Filter Physical18 SlotCost15 Row15 HistLink15
open scoped Classical
noncomputable section

/-- All eligibility gates depend only on the row length and the nominated word
and mask, never on a choice of presentation of the parent. -/
def Guard (w : ℝ) (K : ℕ) (η : ℝ) (S : Finset ℕ) (r : List ℕ) (n : ℕ) : Prop :=
  (n:ℝ) ≤ w^(K+1) ∧ (∃ t : ℕ, Ticket w n K t r) ∧ S ⊆ medium w ∧
    ThinJoin16.BinsOK (medium w) S (PrimeBank15.primeCost w) r (rate w) η

def test (a : ℤ) (w : ℝ) (K : ℕ) (ν η : ℝ) (S : Finset ℕ) (r : List ℕ) : Test :=
  maskedTest a w S r (fun n _ D ↦ Guard w K η S r n ∧ (n:ℝ)*(r.map (rate w)).prod/w^ν ≤ |D|)

/-- Pay the two possible child lengths from one additional exponent of rarity. -/
private lemma pay {w q Z : ℝ} (J : ℕ) (hw : 2 ≤ w) (hq : 0 ≤ q)
    (hz : Z ≤ q * w ^ (-((J+1:ℕ):ℝ)) + q * w ^ (-((J+1:ℕ):ℝ))) : Z*w^J ≤ q := by
  have hw0 : 0 < w := by linarith
  rw [Real.rpow_neg hw0.le,Real.rpow_natCast,pow_succ,←div_eq_mul_inv] at hz
  calc
    Z*w^J ≤ (q/(w^J*w)+q/(w^J*w))*w^J := mul_le_mul_of_nonneg_right hz (pow_nonneg hw0.le _)
    _ = q*(2/w) := by field_simp; ring
    _ ≤ q*1 := mul_le_mul_of_nonneg_left ((div_le_one hw0).2 hw) hq
    _ = _ := mul_one _

/-- The actual integer-key catalogs are uniformly rare. `b` determines the parent
CRT abscissa; on a physical interval starting at `a` one takes `b=-a`.
Only the small-prime divisibility of the actual positive parent and pivot is needed;
there is no all-parent length, ticket, or density premise. -/
theorem rare (K : ℕ) : ∃ν : ℝ, 0 < ν ∧ ∀J : ℕ, ∀ᶠ w : ℝ in atTop,
    ∀ (η : ℝ), η ≤ 1/4 → ∀ (a b : ℤ) (Y m q : ℕ) (S : Finset ℕ) (r : List ℕ),
      0 < q → period w S ≤ q → (∀p∈small (w^2), ¬p∣m ∧ ¬p∣q) →
      (((catalog (test a w K ν η S r) (period w S) q (key b Y (period w S) m)).card):ℝ)*w^J ≤ q := by
  obtain ⟨ν,hν,hcat⟩ := ticket_catalog K
  refine ⟨ν,hν,fun J ↦ ?_⟩
  filter_upwards [hcat ((J+1:ℕ):ℝ),eventually_ge_atTop (2:ℝ)] with w hc hw η hη a b Y m q S r hq hper hf
  have hw1 : 1 ≤ w := by linarith
  let M := period w S
  let v := key b Y M m
  let T := test a w K ν η S r
  have hm := (primorial_controls hw1 S (fun p hp ↦ (hf p hp).1)).2
  have hQ := (primorial_controls hw1 S (fun p hp ↦ (hf p hp).2)).2
  have hU (p : ℕ) (hp : p ∈ medium w ∩ S) : IsUnit (v.u : ZMod p) ∧ q.Coprime p := by
    have h1 := hm p hp; have h2 := hQ p hp
    exact ⟨residues_unit b h1.2.2 (h1.1.coprime_iff_not_dvd.mpr h1.2.1).symm,
      (h2.1.coprime_iff_not_dvd.mpr h2.2.1).symm⟩
  have bound (n : ℕ) : ((fixed T M q n v).card : ℝ) ≤ q*w^(-((J+1:ℕ):ℝ)) := by
    by_cases hg : Guard w K η S r n
    · obtain ⟨hn,⟨t,tk⟩,hs,hbins⟩ := hg
      have h := hc n t r tk hn S η hs hη hbins q hq hper (fun _ ↦ arcs a q v) (slots a w S q n v)
        (slots_sub a w S q n v)
      refine (Nat.cast_le.mpr (fixed_le_card T v _ ?_)).trans h
      intro i hi
      change Guard w K η S r n ∧ _ at hi
      rw [← dev_eq hw1 S a q n v hU r i]; exact hi.2
    · have he : fixed T M q n v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro j hj
        exact hg ((mem_filter.mp hj).2.1)
      rw [he]; simp only [card_empty,Nat.cast_zero]; positivity
  apply pay J hw (Nat.cast_nonneg q)
  exact (Nat.cast_le.mpr (catalog_card T M q v)).trans (by rw [Nat.cast_add]; exact add_le_add (bound _) (bound _))

/-- The true sparse test can be evaluated before a mesoprime is deleted (the
slot table needs no unselected medium primes). -/
theorem genuine_iff {w : ℝ} (hw : 1 ≤ w) (a : ℤ) (Y L K : ℕ) (hL : 0 < L) (ν η : ℝ)
    (S : Finset ℕ) (r : List ℕ) (hf : ∀p∈small (w^2), ¬p∣L) :
    test a w K ν η S r (Keys.length (-a) Y L) (trueRow (-a) (period w S) L) ↔
      let n := size a Y L
      Guard w K η S r n ∧ (n:ℝ)*(r.map (rate w)).prod/w^ν ≤ |SparseDefect (slotHit a L) w n r S| := by
  obtain ⟨hs,hS⟩ := primorial_controls hw S hf
  change Guard w K η S r _ ∧ _ ≤ |maskedDefect _ _ _ _ _| ↔ _
  rw [← size_eq_length a Y hL, ← masked_eq a (M := period w S) hL w S _ r hs hS]; rfl

lemma converts {w ε ν U ρ n : ℝ} (hw : 0 < w) (he : 0 < ε) (hr : 0 ≤ ρ)
    (hh : (2/ε)*w^(-ν)*n ≤ U) : n*ρ/w^ν ≤ ρ*(ε*U/2) := by
  rw [Real.rpow_neg hw.le] at hh
  have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ ε/2 by linarith)
  have h2 : (ε/2)*((2/ε)*(w^ν)⁻¹*n) = n/w^ν := by
    simp only [div_eq_mul_inv]; field_simp
  rw [h2] at h1
  calc
    n*ρ/w^ν = ρ*(n/w^ν) := by ring
    _ ≤ ρ*((ε/2)*U) := mul_le_mul_of_nonneg_left h1 hr
    _ = _ := by ring

/-- Detection by the SAME measured and cheaply funded test, with the actual test's
ticket, signed coordinate, observed core, guard and primorial-times-mask period.
`ν` will be the single precision returned by `rare`, not a new fee depending on the row. -/
theorem funded (K : ℕ) (δ c₀ : ℝ) (hd : 0 < δ) (hc₀ : 0 < c₀) :
    ∃ ε > 0, ∃ η > 0, η ≤ 1/4 ∧ ∀ν : ℝ, 0 < ν → ∀ᶠ w : ℝ in atTop,
    ∀ (b N Y d e : ℕ) (a : ℤ),
      1 < b → 0 < N → w = SlotCost15.base b N → 0 < d → 0 < e → d ≤ Y.sqrt → e ≤ Y.sqrt →
      let L := d.lcm e
      let t := level b Y.sqrt d e / N
      let n := size a Y L
      let U : ℝ := (avoid (slotHit a L) (small w) n).card
      t ≤ K → w^c₀ ≤ n → (∀ p ∈ small (w^2), ¬p ∣ L) →
      (Y : ℝ)*V (small w)*(clip w t+δ)/L < |disc (Z a Y (small (w^2))) ((Y : ℝ)*V (small (w^2))) L| →
      (n : ℝ) ≤ w^(K+1) ∧
      (ε*n*V (small w) < |U-n*V (small w)| ∨ ∃ r ∈ CostPoly15.words K K,
        w^(-((K+2 : ℕ) : ℝ)) ≤ CostMask.pr (medium w) (rate w ∘ PrimeBank15.primeCost w) (fun S ↦
          S ⊆ medium w ∧ ((period w S):ℝ) ≤ Real.exp (4*w) ∧
          test a w K ν η S r (Keys.length (-a) Y L) (trueRow (-a) (period w S) L))) := by
  obtain ⟨ε,hε,η,hη,hhη,H⟩ := funded_anomaly K δ c₀ hd hc₀
  refine ⟨ε,hε,η,hη,hhη,fun ν hν ↦ ?_⟩
  filter_upwards [H (2/ε) ν hν,eventually_ge_atTop (1:ℝ)] with w h hw b N Y d e a hb hN hw' hd' he hdY heY L t n U ht hn hf hbad
  obtain ⟨hmax,hor⟩ := h b N Y d e a hb hN hw' hd' he hdY heY ht hn hf hbad
  refine ⟨hmax,hor.elim Or.inl ?_⟩
  rintro ⟨r,tk,_,hscale,hsucc⟩
  refine Or.inr ⟨r,tk.fixed,hsucc.trans (ThinJoin16.pr_mono _ _ (fun p hp ↦ (atom w hw hp).1.le)
    (fun p hp ↦ (atom w hw hp).2.1) ?_)⟩
  intro S _ hS
  obtain ⟨hs,hbins,hdet,hper⟩ := hS
  refine ⟨hs,hper,(genuine_iff hw a Y L K (Nat.lcm_pos hd' he) ν η S r hf).2 ?_⟩
  have hr : 0 ≤ (r.map (rate w)).prod := (List.prod_pos (fun x hx ↦ by
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    exact Real.rpow_pos_of_pos (zero_lt_one.trans_le hw) _)).le
  exact ⟨⟨hmax,⟨t,tk⟩,hs,hbins⟩,(converts (zero_lt_one.trans_le hw) hε hr hscale).trans hdet⟩

end
end Erdos970.SparseKeys18
#print axioms Erdos970.SparseKeys18.funded
#print axioms Erdos970.SparseKeys18.rare
