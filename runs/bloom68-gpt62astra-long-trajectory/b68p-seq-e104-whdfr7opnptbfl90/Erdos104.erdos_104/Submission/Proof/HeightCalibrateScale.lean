import Submission.Proof.HeightCalibrateSeed

/-! One explicit hierarchy of density constants. All ratios are set BEFORE
any seed/slice. Top-k uses an actual floor of a fixed fraction of `n²`. -/
namespace HeightCalibrate
noncomputable section

def rangeDen (B : ℕ) := 512*B^2
def amp (B : ℕ) := 8192*B + 1024*seedDen (rangeDen B) + 64*rangeDen B + 1
def block (B : ℕ) := 16*B*amp B
def quantDen (B : ℕ) := 256*B^2*amp B
def rounds (B : ℕ) := 2*block B + 1
def cutSize (B n : ℕ) := n^2 / quantDen B
def exceptionCap (B n : ℕ) := n / block B
def largeAt (B : ℕ) := block B + quantDen B + 64*rangeDen B + 1

/-- Integer budgets separate combinatorics from height arithmetic. -/
structure Scale (B n : ℕ) where
  d : ℕ
  t : ℕ
  s : ℕ
  g : ℕ
  h : ℕ
  l : ℕ
  pos : 0 < t
  initial : 4*t+2 ≤ d
  density : B*(d*n+n*s) ≤ n^2
  ambient : 0 < n
  rangePos : 0 < rangeDen B
  large : 64*rangeDen B ≤ n
  reserve : ∀ m z, d*d ≤ 4*m → m ≤ z + 3*exceptionCap B n*n + cutSize B n → n^2 ≤ rangeDen B*z
  seed : 2*t*seedDen (rangeDen B) ≤ n
  room : g*n+n+n*s+3*exceptionCap B n*n+cutSize B n ≤ d*t
  time : n < rounds B*g
  degree : 2*exceptionCap B n+2*t+1+h ≤ d
  tail : cutSize B n < h*(l+1)
  owners : 2*l+2*exceptionCap B n+1 ≤ s
  finish : l+2*exceptionCap B n+2 ≤ d
  top : n^2 ≤ 2*quantDen B*cutSize B n
  minimum : n ≤ block B * min d s

theorem scale_exists {B n : ℕ} (hb : 0 < B) (big : largeAt B ≤ n) : Nonempty (Scale B n) := by
  let u := exceptionCap B n; let a := amp B; let h := a*u; let d := 4*h
  let t := 1024*B*u; let s := 32*u; let D := rangeDen B; let L := seedDen D
  have bpos : 0 < block B := by dsimp [block,amp]; positivity
  have kpos : 0 < quantDen B := by dsimp [quantDen,amp]; positivity
  have hn : 0 < n := by unfold largeAt at big; omega
  have ge : block B ≤ n := by unfold largeAt at big; omega
  have up : 1 ≤ u := (Nat.le_div_iff_mul_le bpos).2 (by simpa)
  have low : block B*u ≤ n := by simpa [mul_comm,u,exceptionCap] using Nat.div_mul_le_self n (block B)
  have high : n ≤ 2*block B*u := by
    have ht : n < (u+1)*block B := (Nat.div_lt_iff_lt_mul bpos).1 (Nat.lt_succ_self u)
    nlinarith only [ht,Nat.mul_le_mul_right (block B) up]
  have e : block B*u = 4*B*d := by dsimp [block,d,h,a]; ring
  have lower : 4*B*d ≤ n := e ▸ low
  have upper : n ≤ 8*B*d := high.trans_eq (by rw [mul_assoc,e]; ring)
  have ap : 8192*B+1024*L+1 ≤ a := by dsimp [a,amp,L,D]; omega
  have slack := Nat.mul_le_mul_right u ap
  have tpos : 0 < t := by dsimp [t]; positivity
  have kp : cutSize B n ≤ d*u := by
    apply Nat.le_of_mul_le_mul_right (c := quantDen B) _ kpos
    have q := Nat.div_mul_le_self (n^2) (quantDen B); change cutSize B n*quantDen B ≤ n^2 at q
    exact q.trans ((Nat.pow_le_pow_left upper 2).trans_eq (by dsimp [d,h,a,quantDen]; ring))
  have bill : 8*(3*u*n + cutSize B n) ≤ d*d := by
    have upn := Nat.mul_le_mul_left (3*u) upper
    have sd : (192*B+8)*u ≤ d := by dsimp [d,h]; nlinarith only [slack,Nat.mul_le_mul_right u hb]
    nlinarith only [upn,kp,Nat.mul_le_mul_right d sd]
  have bign := Nat.mul_le_mul upper upper
  have sld : s ≤ d := by dsimp [s,d,h]; nlinarith only [slack,Nat.mul_le_mul_right u hb]
  refine ⟨⟨d,t,s,4*u,h,8*u,tpos,?_,?_,hn,by dsimp [rangeDen]; positivity,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · dsimp [d,h,t]; nlinarith only [slack,up]
  · have bd : B*(d+s) ≤ n := by nlinarith only [lower,Nat.mul_le_mul_left B sld]
    nlinarith only [Nat.mul_le_mul_right n bd]
  · unfold largeAt at big; omega
  · intro m z hm hz; change m ≤ z + 3*u*n + _ at hz
    have me : d*d ≤ 8*z := by omega
    dsimp [rangeDen]; nlinarith only [bign,Nat.mul_le_mul_left (64*B^2) me]
  · change 2*t*L ≤ n; apply le_trans _ lower
    have al : 1024*L ≤ a := by omega
    dsimp [d,h,t]; nlinarith only [Nat.mul_le_mul_right u (Nat.mul_le_mul_left B al),Nat.zero_le (B*a*u)]
  · change 4*u*n+n+n*s+3*u*n+_ ≤ _; dsimp [s,t]
    nlinarith only [Nat.mul_le_mul_left (40*u) upper,Nat.mul_le_mul_right n up,kp,Nat.mul_le_mul_right (d*u) hb]
  · dsimp [rounds]; nlinarith only [high,up]
  · change 2*u+2*t+1+h ≤ d; dsimp [t,h,d]; nlinarith only [slack,up,Nat.mul_le_mul_right u hb]
  · change cutSize B n ≤ 4*h*u at kp
    have hp : 0 < h := by dsimp [h,a,amp]; positivity
    nlinarith only [kp,hp]
  · change 2*(8*u)+2*u+1 ≤ 32*u; omega
  · change 8*u+2*u+2 ≤ d; dsimp [d,h]; nlinarith only [slack,up,Nat.mul_le_mul_right u hb]
  · have qn : quantDen B ≤ n^2 := by
      have q : quantDen B ≤ n := by unfold largeAt at big; omega
      exact q.trans (by nlinarith only [Nat.mul_le_mul_right n hn])
    have kp : 1 ≤ cutSize B n := (Nat.le_div_iff_mul_le kpos).2 (by simpa)
    have ku : n^2 < (cutSize B n+1)*quantDen B := (Nat.div_lt_iff_lt_mul kpos).1 (Nat.lt_succ_self _)
    nlinarith only [ku,Nat.mul_le_mul_right (quantDen B) kp]
  · rw [min_eq_right sld]; dsimp [s]; nlinarith only [high,Nat.zero_le (block B*u)]
end
end HeightCalibrate
