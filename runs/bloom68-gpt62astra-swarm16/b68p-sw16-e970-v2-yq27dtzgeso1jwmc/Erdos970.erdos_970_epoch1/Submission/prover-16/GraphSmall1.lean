import Submission.R970.SmallHead10
import Submission.GraphCofArea1
import Submission.GraphBalance1
import Submission.GraphSW1

/-! # Positive marked-site mean on all small rational graphs

Uses the genuine signed-cofactor areas, ramified unit progressions and Siegel's theorem;
no hypothesis of prime equidistribution, cofactor supply or site transfer remains. -/

namespace Erdos970.GraphSmall1
open Filter Finset Real GraphCofArea1 GraphEuler5 GraphPrimeSide5 GraphRange1 Annulus

private noncomputable abbrev terms (R : ℝ) : Finset ℕ :=
  (⌊9*R/5⌋₊.primesLE).filter (fun P : ℕ => 11*R/10 ≤ (P:ℝ))

private theorem per_cofactor {K : ℕ} {B R Q w : ℝ} {a : ℤ} {b : ℕ} {c : ℕ → ℕ} {u v : ℤ → ℝ}
    (hb : 0 < b) (ha : a.natAbs.Coprime b) (hQ : 0 ≤ Q) (hR : 0 ≤ R)
    (s : Supply K Q R w a b c u v) (row : RowAt K B R Q) {m : ℤ} (hm : m ∈ signedM K Q a b c) :
    (1/2000 : ℝ)*(v m-u m)*V (unaligned a b (GraphCylinder5.phase c) (inner Q))/(b.totient * log R) -
      R/(log R)^B ≤ (primeBag (terminalBag a b R Q m) (inner Q) (marks Q) a b c m).card := by
  obtain ⟨hne,hcop,hpar,hav,hmark⟩ := s.admissible m hm
  obtain ⟨hlo,huv,hhi,_,hopen,hclosed⟩ := s.window m hm
  have hx : (bm b m : ℝ) ≤ Q^(2*K+2) := by exact_mod_cast s.size m hm
  exact row hb hne ha hcop hpar hx (GraphSelector5.inner_spec hQ) (GraphSelector5.mark_spec hQ)
    hav hmark (by linarith) huv (by linarith) (fun p hp hpu hpv => hopen p hp ⟨hpu,hpv⟩) hclosed

private theorem primeBag_subset {R Q : ℝ} {a m : ℤ} {b : ℕ} {c : ℕ → ℕ}
    (hbR : (b : ℝ) < R) :
    primeBag (terminalBag a b R Q m) (inner Q) (marks Q) a b c m ⊆
    GraphPair1.successfulPrimes a b R Q c (inner Q) (marks Q) (terms R) m := by
  intro P hP
  obtain ⟨hs,hd,hF,hE⟩ := mem_primeBag.mp hP
  obtain ⟨hp,⟨hl,hh⟩,_⟩ := mem_slicePrimes.mp hs
  obtain ⟨hslope,hwin⟩ := terminalBag_spec hbR hs
  refine GraphPair1.mem_successfulPrimes.mpr ⟨mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hp⟩,?_⟩,
    hslope,hd,hwin,hF,hE⟩
  · exact Nat.le_floor (by linarith only [hh])
  · linarith only [hl]

private theorem prime_terms {R : ℝ} (hR : 0 ≤ R) {P : ℕ} (hP : P ∈ terms R) :
    P.Prime ∧ R ≤ (P : ℝ) ∧ (P : ℝ) ≤ 2*R := by
  obtain ⟨h,hlo⟩ := mem_filter.mp hP
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp h
  have hup := (Nat.cast_le (α := ℝ)).mpr hle |>.trans (Nat.floor_le (show 0 ≤ 9*R/5 by positivity))
  exact ⟨hpr,by linarith,by linarith⟩

/-- Uniform positive mean on the complete literal terminal-prime interval, for
every reduced small-height rational and every choice of the actual inner and annular
residue labels. The extra lower relation `(log R)^2 ≤ floor Q - 2` in the public
`SmallHead` specification is not needed for the small-height branch. -/
theorem smallHead : GraphSupply.SmallHead := by
  classical
  intro J hJ
  obtain ⟨w,hw,hsup⟩ := eventually_supply
  have hg := gain_pos (show 1 ≤ (J:ℝ) by exact_mod_cast hJ)
  obtain ⟨Q₁,h₁⟩ := eventually_atTop.mp (hsup J (by exact_mod_cast hJ))
  obtain ⟨Q₂,h₂⟩ := prime_rows GraphSW1.dyadicSW J
  let c := ((1/2000:ℝ) * gain J * w / 2) / (2*log 4)
  refine ⟨c,by dsimp [c]; positivity,?_⟩
  intro A hA
  let K := (J:ℝ)+2
  let B := A*K+2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨max (max Q₁ Q₂) 16,?_⟩
  filter_upwards [h₂ hA.le hB,
    GraphBalance1.eventually_balance (ι:=ℤ) (by norm_num : (0:ℝ)<1/2000) hg hw A K 2 hK,
    eventually_cylinder_height A hA.le J 0, eventually_ge_atTop (2:ℝ)] with R rows hbal hsep hR
  intro Q hQl hQu _ f l hheight
  have h16 := (le_max_right _ _).trans hQl
  have hQ : 1 < Q := by linarith only [h16]
  have hR₀ : 0 < R := by linarith
  have h₁Q := (le_max_left Q₁ Q₂).trans ((le_max_left _ 16).trans hQl)
  have h₂Q := (le_max_right Q₁ Q₂).trans ((le_max_left _ 16).trans hQl)
  have hbR := (hsep (show 2 ≤ Q by linarith) hQu hheight).1
  have hb : 0 < f.den := f.pos
  obtain ⟨u,v,pay⟩ := h₁ Q h₁Q l hb f.reduced hR₀ (by simpa only [Real.rpow_natCast] using hheight)
  let M := signedM J Q f.num f.den l
  let bags := fun m : ℤ ↦ primeBag (terminalBag f.num f.den R Q m) (inner Q) (marks Q) f.num f.den l m
  let marked := GraphPair1.markedIndices f.num f.den Q l (inner Q) (marks Q)
  have hU := (V_pos (S := unaligned f.num f.den (GraphCylinder5.phase l) (inner Q))
    fun p hp ↦ (GraphSelector5.inner_spec (by linarith : 0 ≤ Q) p (mem_unaligned.mp hp).1).1).le
  have hpay := (hbal hQ hQu (B := B) le_rfl M (fun m ↦ v m - u m) (fun m ↦ ((bags m).card:ℝ))
    hb hU pay.card_upper (fun _ hm ↦ per_cofactor hb f.reduced (by linarith) hR₀.le pay
      (rows Q h₂Q hQu) hm) pay.width pay.balance).2
  have dc := GraphPair1.double_count_of_subset (a := f.num) (c := l) (F:=inner Q) (E:=marks Q)
    hb (by linarith : 1 ≤ R) h16 M (terms R) bags (fun _ _ ↦ primeBag_subset hbR)
  simpa only [Nat.cast_sum] using hpay (terms R) (fun P ↦ ((marked P).card:ℝ))
    (fun _ hp ↦ prime_terms hR₀.le hp) (by exact_mod_cast dc)

end Erdos970.GraphSmall1
