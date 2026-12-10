import Submission.EG.PaletteCertificate
import Submission.EG.PaletteSampler
import Submission.EG.Interface

/-! # Reservoir sampling for the protected core

`EG.Palette.exists_reservoirs` retains robust induced graphs with denominator
`(lg n)^60` and width `(lg n)^200`, together with both list-degree guarantees.
`EG.Palette.eventually_peelLayout` is the layout interface. No concentration
of a statistic on non-disjoint matching supports is used.
-/
namespace EG.Palette
noncomputable section
open Finset Selector

/-- The simultaneous output of the sampler before reserving spokes. -/
structure Reservoirs (V : Vs) (E : Ed) (b b' w : ℕ) where
  B : Vs
  C : Vs
  Bsub : B ⊆ V
  Csub : C ⊆ V
  disj : Disjoint B C
  saved : 100*(B ∪ C).card ≤ 99*V.card
  robustB : Robust B (inside E B) b' w
  robustC : Robust C (inside E C) b' w
  t : ℕ
  enough : 1024*b ≤ t
  P : ℕ → Vs
  lists : IsSelection V V (nbr E V) (fun _ => t) (3*b*t) P
  rowB : ∀ x ∈ V, t/5 ≤ (P x ∩ B).card
  rowC : ∀ x ∈ V, t/5 ≤ (P x ∩ C).card

private theorem absorb {K c i j : ℕ} (hk : 32 ≤ K) (hc : c ≤ 32^6) (hij : 6+i ≤ j) :
    c*K^i ≤ K^j := calc
  _ ≤ K^6*K^i := Nat.mul_le_mul_right _ (hc.trans (Nat.pow_le_pow_left hk _))
  _ = _ := (pow_add ..).symm
  _ ≤ _ := Nat.pow_le_pow_right (by omega) hij

set_option exponentiation.threshold 512 in
/-- Two disjoint reservoirs with sampled width `K^200`, where `K = lg n`.
The auxiliary seed modulus is `K^499 / 10000`; in particular the seed size is
`O(K |S| / cleanWidth n)`. Physical labels need not be bounded by `n`. -/
theorem exists_reservoirs {n : ℕ} (hk : 32 ≤ lg n) {V : Vs} {E : Ed}
    (hn : V.card ≤ n) (hv : 2 ≤ V.card) (hOn : On V E)
    (hr : Robust V E (8*betaDen n) (cleanWidth n)) :
    Nonempty (Reservoirs V E (8*betaDen n) ((lg n)^60) ((lg n)^200)) := by
  classical
  let K := lg n
  let b := 8*K^12
  let m := K^499/10000
  let q := 16*K
  let l := K^240
  let w := K^200
  let b' := K^60
  change 32 ≤ K at hk
  have hK : 0 < K := by omega
  have hb : 0 < b := by dsimp [b]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  have hl : 0 < l := pow_pos hK _
  have hlm : l ≤ m := (Nat.le_div_iff_mul_le (by decide : 0 < 10000)).mpr (by
    rw [Nat.mul_comm]; exact absorb hk (by decide) (by decide))
  have hm : 0 < m := hl.trans_le hlm
  have hld : l ≤ m*q := hlm.trans (Nat.le_mul_of_pos_right _ hq)
  have hdt : m*q ≤ 100*(m*q) := by omega
  have hdeg : K ≤ m*q := (show K ≤ q by dsimp [q]; omega).trans (Nat.le_mul_of_pos_left _ hm)
  have hquota : 3*(100*(m*q)) ≤ cleanWidth n := calc
    _ ≤ (m*10000)*K := by dsimp only [q]; nlinarith only [Nat.zero_le (m*K)]
    _ ≤ K^499*K := Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    _ = _ := (pow_succ K 499).symm
  obtain ⟨P,sel⟩ := exists_robust_selection hr hv hquota
  have hP (x : ℕ) (_ : x ∈ V) : P x ⊆ V := fun y hy => (hOn x y (sel.edge_mem hy)).2.1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < V.card by omega)
  have htv : 100*(m*q) ≤ V.card := (sel.card_eq x hx).symm.le.trans (card_le_card (hP x hx))
  have hlv : l ≤ V.card := hld.trans (hdt.trans htv)
  have hlog : 1 + lg l + 4*lg V.card ≤ 6*K := by
    have h1 : lg l ≤ K := lg_mono (hlv.trans hn)
    have h2 : lg V.card ≤ K := lg_mono hn
    omega
  have hsplit : 32*l*(1+lg l+4*lg V.card) ≤ cleanWidth n := calc
    _ ≤ 32*l*(6*K) := Nat.mul_le_mul_left _ hlog
    _ = 192*K^241 := by dsimp only [l]; ring
    _ ≤ _ := absorb hk (by decide) (by decide)
  have hwidth : 3*l*1 ≤ 2*cleanWidth n := by
    have h : 3*l ≤ cleanWidth n := absorb hk (by decide) (by decide)
    omega
  obtain ⟨L,hLE,hdis,hrob⟩ := Color.exists_robust_lanes_lg V E hr hb hl hwidth hsplit
  let X := shadow V P q
  have hX (I : Vs) : X I ⊆ V := filter_subset ..
  choose M hwit hsize using fun (I : Vs) (a : Fin l) => exists_witness (hX I) hb (hrob a)
  have hscale : 9600*b*K ≤ m := calc
    _ = 76800*K^13 := by dsimp only [b]; ring
    _ ≤ l := absorb hk (by decide) (by decide)
    _ ≤ _ := hlm
  have hN := card_le_exp_lg hn
  have hl' : (l : ℝ) ≤ Real.exp K := (show (l : ℝ) ≤ V.card by exact_mod_cast hlv).trans hN
  obtain ⟨B,hB,C,hC,hbc,hsave,hrowB,hrowC,hgoodB,hgoodC⟩ := exists_samples hb (show 8 ≤ K by omega)
    hN hl' hscale hdeg htv P hP sel.card_eq X hX L M hwit hsize
  have hbudget : 2*(V.card : ℝ)*Real.exp (-(q : ℝ)/8) ≤ 1/2 := by
    have h := small_budget (show 8 ≤ K by omega) hN (z := -(q : ℝ)/8) (by dsimp [q]; push_cast; linarith)
    linarith only [h]
  have hw : 2048*b*w ≤ l := calc
    _ = 16384*K^212 := by dsimp only [b,w]; ring
    _ ≤ _ := absorb hk (by decide) (by decide)
  have hlanes : 320*b*w ≤ l := calc
    _ ≤ 2048*b*w := by gcongr; decide
    _ ≤ _ := hw
  have hden : 1024*b*(300*b+2) ≤ b' := calc
    _ ≤ 1024*b*(2402*K^12) := Nat.mul_le_mul_left _ (by dsimp only [b]; have := pow_pos hK 12; omega)
    _ = (1024*8*2402)*K^24 := by dsimp only [b]; ring
    _ ≤ _ := absorb hk (by decide) (by decide)
  have good (H : Vs) (hH : H ⊆ V) (hrow : ∀ x ∈ V, 20*(m*q) ≤ (P x ∩ H).card)
      (hgood : ¬ BadTests V m X M H) : Robust H (inside E H) b' w :=
    robust_of_certificates hb hm hq sel hH hrow (hw.trans hld) hden hbudget hlanes L hLE hdis M hwit hsize
      (fun I hi hip hiv a => le_of_not_gt fun ha => hgood ⟨I,hi,hip,hiv,a,ha⟩)
  have henough : 1024*b ≤ 100*(m*q) := calc
    _ = 8192*K^12 := by dsimp only [b]; ring
    _ ≤ l := absorb hk (by decide) (by decide)
    _ ≤ _ := hld.trans hdt
  refine ⟨⟨B,C,hB,hC,hbc,hsave,good B hB hrowB hgoodB,good C hC hrowC hgoodC,
    100*(m*q),henough,P,sel,?_,?_⟩⟩
  · intro y hy; have := hrowB y hy; omega
  · intro y hy; have := hrowC y hy; omega

/-- Convert the simultaneous sampler guarantees into the actual layout;
`exists_two_spokes` is applied to the capped lists, not to the full lists of
neighbors, which need not have a bounded incoming degree. -/
theorem Reservoirs.peelLayout {n b b' w : ℕ} {V : Vs} {E : Ed} (R : Reservoirs V E b b' w)
    (hV : V.Nonempty) (hn : V.card ≤ n) (hb : 0 < b) (hb' : 0 < b')
    (hw : 1024*(48*b+1)*b'*(lg n)^2 ≤ w) : Nonempty (PeelLayout V E) := by
  obtain ⟨x,hx⟩ := hV
  have ht : R.t ≤ V.card := (R.lists.card_eq x hx).symm.le.trans
    (card_le_card ((R.lists.allowed x).trans inter_subset_right))
  have hcap : 48*b ≤ n := by have := R.enough; omega
  obtain ⟨LB,LC,hsp⟩ := exists_two_spokes hb R.enough
    (fun y hy => R.rowB y (mem_sdiff.mp hy).1) (fun y hy => R.rowC y (mem_sdiff.mp hy).1)
    (fun y _ => R.lists.incoming_le y)
  have allow (y) : R.P y ⊆ nbr E V y := (R.lists.allowed y).trans inter_subset_left
  have hsp' : ReservedSpokes V R.B R.C (nbr E V) 2 (48*b) LB LC :=
    ⟨hsp.first.mono_lists allow,hsp.second.mono_lists allow,
      hsp.edge_disjoint,hsp.card_le⟩
  exact ⟨⟨R.B,R.C,R.Bsub,R.Csub,R.disj,R.saved,48*b,LB,LC,hsp',
    R.robustB.routable hb' ((card_le_card R.Bsub).trans hn) hcap hw,
    R.robustC.routable hb' ((card_le_card R.Csub).trans hn) hcap hw⟩⟩

/-- Explicit binary-size threshold for the layout interface. -/
theorem exists_peelLayout {n : ℕ} (hk : 32 ≤ lg n) {V : Vs} {E : Ed}
    (hn : V.card ≤ n) (hv : 2 ≤ V.card) (hOn : On V E)
    (hr : Robust V E (8*betaDen n) (cleanWidth n)) : Nonempty (PeelLayout V E) := by
  obtain ⟨R⟩ := exists_reservoirs hk hn hv hOn hr
  let K := lg n
  have hK : 0 < K := by dsimp [K]; omega
  apply R.peelLayout (card_pos.mp (by omega)) hn (by dsimp [betaDen]; positivity) (by positivity)
  change 1024*(48*(8*K^12)+1)*K^60*K^2 ≤ K^200
  calc
    _ ≤ 1024*(385*K^12)*K^60*K^2 := by
      have h : 48*(8*K^12)+1 ≤ 385*K^12 := by have := pow_pos hK 12; omega
      gcongr
    _ = (1024*385)*K^74 := by ring
    _ ≤ _ := absorb hk (by decide) (by decide)

/-- For all sufficiently large ambient orders, every nontrivial robust core
at the protected-patch denominator and cleanup width admits a peel layout. -/
theorem eventually_peelLayout : ∀ᶠ n : ℕ in Filter.atTop, ∀ {V : Vs} {E : Ed},
    V.card ≤ n → 2 ≤ V.card → On V E → Robust V E (8*betaDen n) (cleanWidth n) →
    Nonempty (PeelLayout V E) := by
  filter_upwards [Filter.eventually_ge_atTop (2^32 : ℕ)] with n hn
  have h := Nat.le_log_of_pow_le (by decide : 1 < 2) hn
  exact fun _ _ hN hv hOn hr => exists_peelLayout (by rw [lg,Nat.log2_eq_log_two]; omega) hN hv hOn hr

end
end EG.Palette
