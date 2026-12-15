import Submission.Erdos647Bound.Blocks.Block00
import Submission.Erdos647Bound.Blocks.Block01
import Submission.Erdos647Bound.Blocks.Block02
import Submission.Erdos647Bound.Blocks.Block03
import Submission.Erdos647Bound.Blocks.Block04
import Submission.Erdos647Bound.Blocks.Block05
import Submission.Erdos647Bound.Blocks.Block06
import Submission.Erdos647Bound.Blocks.Block07
import Submission.Erdos647Bound.Blocks.Block08
import Submission.Erdos647Bound.Blocks.Block09
import Submission.Erdos647Bound.Blocks.Block10
import Submission.Erdos647Bound.Blocks.Block11
import Submission.Erdos647Bound.Blocks.Block12
import Submission.Erdos647Bound.Blocks.Block13
import Submission.Erdos647Bound.Blocks.Block14
import Submission.Erdos647Bound.Blocks.Block15
import Submission.Erdos647Bound.Blocks.Block16
import Submission.Erdos647Bound.Blocks.Block17
import Submission.Erdos647Bound.Blocks.Block18
import Submission.Erdos647Bound.Blocks.Block19
import Submission.Erdos647Bound.Blocks.Block20
import Submission.Erdos647Bound.Blocks.Block21
import Submission.Erdos647Bound.Blocks.Block22
import Submission.Erdos647Bound.Blocks.Block23
import Submission.Erdos647Bound.Blocks.Block24
import Submission.Erdos647Bound.Blocks.Block25
import Submission.Erdos647Bound.Blocks.Block26
import Submission.Erdos647Bound.Blocks.Block27
import Submission.Erdos647Bound.Blocks.Block28
import Submission.Erdos647Bound.Blocks.Block29
import Submission.Erdos647Bound.Blocks.Block30
import Submission.Erdos647Bound.Blocks.Block31
import Submission.Erdos647Bound.Blocks.Block32
import Submission.Erdos647Bound.Blocks.Block33
import Submission.Erdos647Bound.Blocks.Block34
import Submission.Erdos647Bound.Blocks.Block35
import Submission.Erdos647Bound.Blocks.Block36
import Submission.Erdos647Bound.Blocks.Block37
import Submission.Erdos647Bound.Blocks.Block38
import Submission.Erdos647Bound.Blocks.Block39
import Submission.Erdos647Bound.Blocks.Block40
import Submission.Erdos647Bound.Blocks.Block41
import Submission.Erdos647Bound.Blocks.Block42
import Submission.Erdos647Bound.Blocks.Block43
import Submission.Erdos647Bound.Blocks.Block44
import Submission.Erdos647Bound.Blocks.Block45
import Submission.Erdos647Bound.Blocks.Block46
import Submission.Erdos647Bound.Blocks.Block47
import Submission.Erdos647Bound.Blocks.Block48
import Submission.Erdos647Bound.Blocks.Block49
import Submission.Erdos647Bound.Blocks.Block50
import Submission.Erdos647Bound.Blocks.Block51
import Submission.Erdos647Bound.Blocks.Block52
import Submission.Erdos647Bound.Blocks.Block53
import Submission.Erdos647Bound.Blocks.Block54
import Submission.Erdos647Bound.Blocks.Block55

/-! Bounded sieve assembled without expanding or concatenating its data. -/
namespace Erdos647Bound.Data
open Erdos647Bound
set_option maxRecDepth 65536
set_option maxHeartbeats 0

theorem block_sound (start size : ℕ) (cs : List ℕ)
    (hc : check start cs=true) (hlen : cs.length=size)
    (k : ℕ) (hlo : start≤k) (hhi : k<start+size)
    (hp : FivePrimes k) : k ∈ exceptions := by
  have hj : k-start < cs.length := by rw [hlen]; omega
  have hv := check_correct start cs hc (k-start) hj
  have hv' : Valid k (lookup cs (k-start)) := by simpa [Nat.add_sub_of_le hlo] using hv
  exact valid_fiveprime_exception k _ hv' hp

theorem five_primes_exception (k : ℕ) (hlo : 1≤k) (hhi : k≤27750)
    (hp : FivePrimes k) : k ∈ exceptions := by
  by_cases h28 : k≤14000
  · by_cases h14 : k≤7000
    · by_cases h7 : k≤3500
      · by_cases h3 : k≤1500
        · by_cases h1 : k≤500
          · exact block_sound 1 500 block00 check00 len00 k (by omega) (by omega) hp
          · by_cases h2 : k≤1000
            · exact block_sound 501 500 block01 check01 len01 k (by omega) (by omega) hp
            · exact block_sound 1001 500 block02 check02 len02 k (by omega) (by omega) hp
        · by_cases h5 : k≤2500
          · by_cases h4 : k≤2000
            · exact block_sound 1501 500 block03 check03 len03 k (by omega) (by omega) hp
            · exact block_sound 2001 500 block04 check04 len04 k (by omega) (by omega) hp
          · by_cases h6 : k≤3000
            · exact block_sound 2501 500 block05 check05 len05 k (by omega) (by omega) hp
            · exact block_sound 3001 500 block06 check06 len06 k (by omega) (by omega) hp
      · by_cases h10 : k≤5000
        · by_cases h8 : k≤4000
          · exact block_sound 3501 500 block07 check07 len07 k (by omega) (by omega) hp
          · by_cases h9 : k≤4500
            · exact block_sound 4001 500 block08 check08 len08 k (by omega) (by omega) hp
            · exact block_sound 4501 500 block09 check09 len09 k (by omega) (by omega) hp
        · by_cases h12 : k≤6000
          · by_cases h11 : k≤5500
            · exact block_sound 5001 500 block10 check10 len10 k (by omega) (by omega) hp
            · exact block_sound 5501 500 block11 check11 len11 k (by omega) (by omega) hp
          · by_cases h13 : k≤6500
            · exact block_sound 6001 500 block12 check12 len12 k (by omega) (by omega) hp
            · exact block_sound 6501 500 block13 check13 len13 k (by omega) (by omega) hp
    · by_cases h21 : k≤10500
      · by_cases h17 : k≤8500
        · by_cases h15 : k≤7500
          · exact block_sound 7001 500 block14 check14 len14 k (by omega) (by omega) hp
          · by_cases h16 : k≤8000
            · exact block_sound 7501 500 block15 check15 len15 k (by omega) (by omega) hp
            · exact block_sound 8001 500 block16 check16 len16 k (by omega) (by omega) hp
        · by_cases h19 : k≤9500
          · by_cases h18 : k≤9000
            · exact block_sound 8501 500 block17 check17 len17 k (by omega) (by omega) hp
            · exact block_sound 9001 500 block18 check18 len18 k (by omega) (by omega) hp
          · by_cases h20 : k≤10000
            · exact block_sound 9501 500 block19 check19 len19 k (by omega) (by omega) hp
            · exact block_sound 10001 500 block20 check20 len20 k (by omega) (by omega) hp
      · by_cases h24 : k≤12000
        · by_cases h22 : k≤11000
          · exact block_sound 10501 500 block21 check21 len21 k (by omega) (by omega) hp
          · by_cases h23 : k≤11500
            · exact block_sound 11001 500 block22 check22 len22 k (by omega) (by omega) hp
            · exact block_sound 11501 500 block23 check23 len23 k (by omega) (by omega) hp
        · by_cases h26 : k≤13000
          · by_cases h25 : k≤12500
            · exact block_sound 12001 500 block24 check24 len24 k (by omega) (by omega) hp
            · exact block_sound 12501 500 block25 check25 len25 k (by omega) (by omega) hp
          · by_cases h27 : k≤13500
            · exact block_sound 13001 500 block26 check26 len26 k (by omega) (by omega) hp
            · exact block_sound 13501 500 block27 check27 len27 k (by omega) (by omega) hp
  · by_cases h42 : k≤21000
    · by_cases h35 : k≤17500
      · by_cases h31 : k≤15500
        · by_cases h29 : k≤14500
          · exact block_sound 14001 500 block28 check28 len28 k (by omega) (by omega) hp
          · by_cases h30 : k≤15000
            · exact block_sound 14501 500 block29 check29 len29 k (by omega) (by omega) hp
            · exact block_sound 15001 500 block30 check30 len30 k (by omega) (by omega) hp
        · by_cases h33 : k≤16500
          · by_cases h32 : k≤16000
            · exact block_sound 15501 500 block31 check31 len31 k (by omega) (by omega) hp
            · exact block_sound 16001 500 block32 check32 len32 k (by omega) (by omega) hp
          · by_cases h34 : k≤17000
            · exact block_sound 16501 500 block33 check33 len33 k (by omega) (by omega) hp
            · exact block_sound 17001 500 block34 check34 len34 k (by omega) (by omega) hp
      · by_cases h38 : k≤19000
        · by_cases h36 : k≤18000
          · exact block_sound 17501 500 block35 check35 len35 k (by omega) (by omega) hp
          · by_cases h37 : k≤18500
            · exact block_sound 18001 500 block36 check36 len36 k (by omega) (by omega) hp
            · exact block_sound 18501 500 block37 check37 len37 k (by omega) (by omega) hp
        · by_cases h40 : k≤20000
          · by_cases h39 : k≤19500
            · exact block_sound 19001 500 block38 check38 len38 k (by omega) (by omega) hp
            · exact block_sound 19501 500 block39 check39 len39 k (by omega) (by omega) hp
          · by_cases h41 : k≤20500
            · exact block_sound 20001 500 block40 check40 len40 k (by omega) (by omega) hp
            · exact block_sound 20501 500 block41 check41 len41 k (by omega) (by omega) hp
    · by_cases h49 : k≤24500
      · by_cases h45 : k≤22500
        · by_cases h43 : k≤21500
          · exact block_sound 21001 500 block42 check42 len42 k (by omega) (by omega) hp
          · by_cases h44 : k≤22000
            · exact block_sound 21501 500 block43 check43 len43 k (by omega) (by omega) hp
            · exact block_sound 22001 500 block44 check44 len44 k (by omega) (by omega) hp
        · by_cases h47 : k≤23500
          · by_cases h46 : k≤23000
            · exact block_sound 22501 500 block45 check45 len45 k (by omega) (by omega) hp
            · exact block_sound 23001 500 block46 check46 len46 k (by omega) (by omega) hp
          · by_cases h48 : k≤24000
            · exact block_sound 23501 500 block47 check47 len47 k (by omega) (by omega) hp
            · exact block_sound 24001 500 block48 check48 len48 k (by omega) (by omega) hp
      · by_cases h52 : k≤26000
        · by_cases h50 : k≤25000
          · exact block_sound 24501 500 block49 check49 len49 k (by omega) (by omega) hp
          · by_cases h51 : k≤25500
            · exact block_sound 25001 500 block50 check50 len50 k (by omega) (by omega) hp
            · exact block_sound 25501 500 block51 check51 len51 k (by omega) (by omega) hp
        · by_cases h54 : k≤27000
          · by_cases h53 : k≤26500
            · exact block_sound 26001 500 block52 check52 len52 k (by omega) (by omega) hp
            · exact block_sound 26501 500 block53 check53 len53 k (by omega) (by omega) hp
          · by_cases h55 : k≤27500
            · exact block_sound 27001 500 block54 check54 len54 k (by omega) (by omega) hp
            · exact block_sound 27501 250 block55 check55 len55 k (by omega) (by omega) hp

#print axioms five_primes_exception
end Erdos647Bound.Data
