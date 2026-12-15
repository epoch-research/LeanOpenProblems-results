import Submission.Erdos68FixedPoint
import Submission.Erdos68Denominator

/-!
# A uniform finite denominator bound from fixed-point floors

The denominator exclusion here is uniform, unlike the structured factorial
exclusions.  A fixed-point rounding bracket for the finite partial sum, the
proved tail bound, and a checked pair of adjacent Farey fractions yield a
lower bound for the denominator of any rational value of the series.  This is
still a finite result and does not prove irrationality.
-/

namespace Erdos68FixedPointFarey

open Erdos68Window Erdos68FixedPoint

set_option maxRecDepth 8192
set_option maxHeartbeats 20000000

/-- Soundness of a pair of integer comparisons giving a Farey bracket.
    The extra `K` grid units cover the entire scaled positive tail. -/
theorem bracket_of_rounded_comparisons
    (n K a b c d : ℕ) (hn : 3 ≤ n) (hK : 0 < K) (hb : 0 < b) (hd : 0 < d)
    (hlo : a * K * n.factorial < roundedSum (K * n.factorial) (n - 1) * b)
    (hhi : (roundedSum (K * n.factorial) (n - 1) + (n - 1) + K) * d <
      c * K * n.factorial) :
    (a : ℝ) / (b : ℝ) < series ∧ series < (c : ℝ) / (d : ℝ) := by
  let Z := roundedSum (K * n.factorial) (n - 1)
  have hKR : (0 : ℝ) < K := by exact_mod_cast hK
  have hFR : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn1R : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlowR : (Z : ℝ) / K ≤ (n.factorial : ℝ) * (A n : ℝ) := by
    have h := (roundedSum_bounds n K hK).1
    change (Z : ℚ) / K ≤ (n.factorial : ℚ) * A n at h
    have hR := (Rat.cast_le (K := ℝ)).2 h
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using hR
  have huppR : (n.factorial : ℝ) * (A n : ℝ) ≤
      ((Z + (n - 1) : ℕ) : ℝ) / K := by
    have h := (roundedSum_bounds n K hK).2
    change (n.factorial : ℚ) * A n ≤ ((Z + (n - 1) : ℕ) : ℚ) / K at h
    have hR := (Rat.cast_le (K := ℝ)).2 h
    simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] using hR
  have ht := scaled_tail_bounds n hn
  have htpos : (0 : ℝ) < (n.factorial : ℝ) * (series - (A n : ℝ)) := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have ht1 := ht.1
    change 1 / ((n : ℝ) + 1) < (n.factorial : ℝ) * (series - (A n : ℝ)) at ht1
    exact hpos.trans ht1
  have htupper : (n.factorial : ℝ) * (series - (A n : ℝ)) < 1 := by
    have hsmall : (1 : ℝ) / n ≤ 1 := (div_le_one hnR).2 hn1R
    have ht2 := ht.2
    change (n.factorial : ℝ) * (series - (A n : ℝ)) < 1 / (n : ℝ) at ht2
    exact ht2.trans_le hsmall
  have hscaledLow : (Z : ℝ) / K < (n.factorial : ℝ) * series := by
    nlinarith
  have hscaledHigh : (n.factorial : ℝ) * series <
      ((Z + (n - 1) : ℕ) : ℝ) / K + 1 := by
    nlinarith
  have hL := mul_lt_mul_of_pos_left hscaledLow hKR
  have hU := mul_lt_mul_of_pos_left hscaledHigh hKR
  have hLsimple : (K : ℝ) * ((Z : ℝ) / K) = Z := by
    field_simp
  have hUsimple : (K : ℝ) * (((Z + (n - 1) : ℕ) : ℝ) / K + 1) =
      ((Z + (n - 1) + K : ℕ) : ℝ) := by
    push_cast
    field_simp
  rw [hLsimple] at hL
  rw [hUsimple] at hU
  have hloR : (a : ℝ) * K * n.factorial < (Z : ℝ) * b := by exact_mod_cast hlo
  have hhiR : ((Z + (n - 1) + K : ℕ) : ℝ) * d < (c : ℝ) * K * n.factorial := by
    exact_mod_cast hhi
  have hKF : (0 : ℝ) < (K : ℝ) * (n.factorial : ℝ) := mul_pos hKR hFR
  constructor
  · apply (div_lt_iff₀ hbR).2
    have hprod := mul_lt_mul_of_pos_right hL hbR
    have h : (a : ℝ) * ((K : ℝ) * (n.factorial : ℝ)) <
        (series * (b : ℝ)) * ((K : ℝ) * (n.factorial : ℝ)) := by
      nlinarith
    exact lt_of_mul_lt_mul_right h hKF.le
  · apply (lt_div_iff₀ hdR).2
    have hprod := mul_lt_mul_of_pos_right hU hdR
    have h : (series * (d : ℝ)) * ((K : ℝ) * (n.factorial : ℝ)) <
        (c : ℝ) * ((K : ℝ) * (n.factorial : ℝ)) := by
      nlinarith
    exact lt_of_mul_lt_mul_right h hKF.le

/-- Endpoints for the cutoff-500 Farey bracket.  They are data; their
    arithmetic properties and the bracket are checked below. -/
private def leftNum : ℕ := 1660446064863932069183262598628432062393780591432860397328718200660653244352662115299516169762596164619966829200014066916305223689823315574778995387380371234068397917737828388266275520293541277027021829494706942493989319663881417869589324148281103483573215375344801487643586433962034857677672344905234528532051028772067279231786815561732612208202053975722070589894583405003067021887297672555273265191980212469637356208184878195327835629759351408069263334243048818143650674424234799888975991932394372561051196862059016631802336856690811532194862760928580399466977791666

private def leftDen : ℕ := 1324649152871906359349463097493870546330802972672551282094202458471986083414101551164714931521818214383853079201265502596693223755357105602710618016867821224800114468137569264150830488013101817915809428119696436543683713430513433262804008413491905954077073586887380157794090232026749953405448618924090103943904730744239833733559503038953952482513000713693592269958777458521217092042779838790051072714639985341007386393207900439475816619159639291627007392892031884474744953073199853499188447070878739842745570468404722986573962351963930830649352178935471979735074782245

private def rightNum : ℕ := 469331681244180723850566515136506757257130381620457673455086295421570660628033796194364849837477687181320316957699832221491664344478410885151885418989581005257835581788975034531485343963547903121966463106897193423246624075840592631817912312067571646193119611313177735529301615909201416171276752744717004054725702121007898257264374062811839102675950060060980891423483502445307920565549673076475166322002990293956246857699125877887893072515118238383324427185451546788843191498212378154806620956560446438176417513293536188306556022080138899062832820033013759034538219303

private def rightDen : ℕ := 374417349127806672999091981428223814244478459470463860560660282070035635992891657105760188579636525947779843672070049631720368705190580233718113948911472322032631615409375931178883242377120662512955408451633386553281989844187845802184128902970503861015476281782806303557269302824317649768446943000891944190853597909370265012262757128026063239599022687533179095197871968560052965812057959030336079012404414414394334183350882109908425900857265206963761992679270315927342804068129199542542701778973723105043618189430652383775603229335679416202115191473605760507334174649

private def rounded500 : ℕ :=
  roundedSum (gridScale * (500 : ℕ).factorial) 499

/-- Exact integer comparisons for the whole rounded interval, with a full
    scaled-tail budget; evaluated in Lean's kernel. -/
private theorem rounded500_certificate :
    leftNum * gridScale * (500 : ℕ).factorial < rounded500 * leftDen ∧
    (rounded500 + 499 + gridScale) * rightDen <
      rightNum * gridScale * (500 : ℕ).factorial := by
  decide +kernel

/-- The actual infinite series lies between the displayed rational endpoints. -/
theorem farey_bracket_500 :
    (leftNum : ℝ) / (leftDen : ℝ) < series ∧
      series < (rightNum : ℝ) / (rightDen : ℝ) := by
  apply bracket_of_rounded_comparisons 500 gridScale leftNum leftDen rightNum rightDen
    (by norm_num) gridScale_pos (by norm_num [leftDen]) (by norm_num [rightDen])
  · exact rounded500_certificate.1
  · exact rounded500_certificate.2

/-- The endpoints are adjacent Farey fractions. -/
private theorem farey_determinant_500 :
    (rightNum : ℤ) * (leftDen : ℤ) - (leftNum : ℤ) * (rightDen : ℤ) = 1 := by
  norm_num [rightNum, leftDen, leftNum, rightDen]

/-- Any rational value of the series has reduced denominator exceeding
    `10^567`. This is a finite uniform bound, not irrationality. -/
theorem rational_denominator_gt_pow567 (q : ℚ) (hq : series = (q : ℝ)) :
    10 ^ 567 < q.den := by
  have hl := farey_bracket_500.1
  have hu := farey_bracket_500.2
  rw [hq] at hl hu
  have hb : (0 : ℤ) < (leftDen : ℤ) := by norm_num [leftDen]
  have hd : (0 : ℤ) < (rightDen : ℤ) := by norm_num [rightDen]
  have h := Erdos68Finite.farey_denominator_bound
    (leftNum : ℤ) (leftDen : ℤ) (rightNum : ℤ) (rightDen : ℤ)
    hb hd farey_determinant_500 q
    (by simpa only [Int.cast_natCast] using hl)
    (by simpa only [Int.cast_natCast] using hu)
  have hden : leftDen + rightDen ≤ q.den := by exact_mod_cast h
  have hlarge : (10 : ℕ) ^ 567 < leftDen + rightDen := by
    decide +kernel
  exact hlarge.trans_le hden

/-- The same uniform bound with the original series written explicitly. -/
theorem rational_denominator_gt_pow567_explicit (q : ℚ)
    (hq : (q : ℝ) = ∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) :
    10 ^ 567 < q.den := by
  apply rational_denominator_gt_pow567 q
  change (∑' n : ℕ, 1 / ((n + 2).factorial - 1 : ℝ)) = (q : ℝ)
  exact hq.symm

#print axioms rounded500_certificate
#print axioms farey_bracket_500
#print axioms rational_denominator_gt_pow567
#print axioms rational_denominator_gt_pow567_explicit

end Erdos68FixedPointFarey
