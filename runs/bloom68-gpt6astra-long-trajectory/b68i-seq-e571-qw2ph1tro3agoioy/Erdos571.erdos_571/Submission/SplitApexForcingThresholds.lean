import Submission.SplitApexForcingEnvelope

/-!
# Acyclic integer constants and the universal finite pure forcing theorem

`Budget` uses the shorter threshold `f = F a` only. `currentThreshold` also
uses the maximum of strictly-earlier products. In particular neither the
current threshold nor any host parameter occurs in its own definition.
The reservoir is fixed before the degree scale; all constants are integers.
-/
noncomputable section
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Erdos571.SplitApex.Forcing
open Finset SimpleGraph OrientedTheta Rich

structure Budget where
  C : ℕ
  A : ℕ
  B : ℕ
  M : ℕ
  W : ℕ
  Λ : ℕ
  N : ℕ
  h : ℕ
  R : ℕ
  S : ℕ
  Xmin : ℕ
  D : ℕ

/-- The complete fixed constant ledger, in dependency order. The parameter
`n` counts connector middles and `a+1` is the bad-path length. -/
def budget (n m K T a f : ℕ) : Budget :=
  let C := 8*T*f*(a+2)^2
  let A := 16*C*K^a
  let B := 2*A*K
  let M := 4*B*m
  let W := n+1+M+2+m+n*m^2
  let Λ := W+1
  let N := 2*B*Λ
  let h := n-a
  let R := (a+1)+1+M+N*h+h+2
  let S := 1+R+((a+1)+1+M)+N*(h+1)+Λ*a+16*C*(a+1)*R*K^(a+1)
  let Xmin := 4*B*m*2^M
  let D := 1+2*A+A*(Xmin+2)
  ⟨C,A,B,M,W,Λ,N,h,R,S,Xmin,D⟩

def currentThreshold (n m K T a : ℕ) (F : ℕ → ℕ) : ℕ :=
  1+a^2*(4*(2*(budget n m K T a (F a)).S)*(a+2)^a+1)*previousProduct F (a+1)

/-- Current-step constants depend only on strictly shorter indices. -/
theorem currentThreshold_congr (n m K T a : ℕ) (F F' : ℕ → ℕ)
    (hF : ∀ i, i < a+1 → F i = F' i) :
    currentThreshold n m K T a F = currentThreshold n m K T a F' := by
  unfold currentThreshold
  rw [hF a (by omega),previousProduct_congr F F' (a+1) hF]

theorem currentThreshold_pos (n m K T a : ℕ) (F : ℕ → ℕ) :
    0 < currentThreshold n m K T a F := by unfold currentThreshold; omega

theorem budget_C_pos (n m K T a f : ℕ) (hT : 0 < T) (hf : 0 < f) :
    0 < (budget n m K T a f).C := by dsimp [budget]; positivity

theorem budget_A_pos (n m K T a f : ℕ) (hK : 0 < K) (hT : 0 < T) (hf : 0 < f) :
    0 < (budget n m K T a f).A := by dsimp [budget]; positivity

theorem budget_S_pos (n m K T a f : ℕ) : 0 < (budget n m K T a f).S := by
  dsimp [budget]; omega

theorem budget_D_pos (n m K T a f : ℕ) : 0 < (budget n m K T a f).D := by
  dsimp [budget]; omega

theorem budget_Λ_pos (n m K T a f : ℕ) : 0 < (budget n m K T a f).Λ := by
  dsimp [budget]; omega

theorem budget_reservoir (n m K T a f : ℕ) :
    (budget n m K T a f).M ≤ (budget n m K T a f).R := by dsimp [budget]; omega

theorem budget_prefix_cost (n m K T a f : ℕ) :
    16*(budget n m K T a f).C*(a+1)*(budget n m K T a f).R*K^(a+1) ≤
      2*(budget n m K T a f).S := by dsimp [budget]; omega

theorem budget_R_le_S (n m K T a f : ℕ) :
    (budget n m K T a f).R ≤ (budget n m K T a f).S := by dsimp [budget]; omega

theorem budget_tail_margin (n m K T a f : ℕ) :
    (a+1)+1+(budget n m K T a f).M+(budget n m K T a f).N*(n-a)+(n-a)+1 <
      (budget n m K T a f).R := by dsimp [budget]; omega

theorem budget_restore_margin (n m K T a f : ℕ) :
    (a+1)+1+(budget n m K T a f).M+(budget n m K T a f).N*((n-a)+1)+
      (budget n m K T a f).Λ*a < (budget n m K T a f).S := by dsimp [budget]; omega

theorem budget_copy_margin (n m K T a f : ℕ) :
    m^2*n < (budget n m K T a f).Λ := by
  dsimp [budget]
  rw [Nat.mul_comm n (m^2)]
  omega

theorem budget_degree_margin (n m K T a f : ℕ) :
    2*(budget n m K T a f).A ≤ (budget n m K T a f).D := by dsimp [budget]; omega

theorem budget_right_margin (n m K T a f : ℕ) :
    (budget n m K T a f).A*((budget n m K T a f).Xmin+2) <
      (budget n m K T a f).D := by dsimp [budget]; omega

/-- Universal finite pure common-prefix forcing for the SAME exact envelope
at every admissible-path length. The result in fact does not need the host's
bipartiteness or its lower-degree bound: these are allowed by the frozen
contract but are unnecessary for this finite forcing implication. -/
theorem pure_bad_admissible_forcing
    {V : Type*} [Fintype V] (B : SimpleGraph V) (σ : B.Coloring Bool)
    (hm : 0 < Fintype.card V) (n K T a : ℕ) (hK : 0 < K) (hT : 0 < T)
    (ha : 0 < a) (han : a ≤ n) (F : ℕ → ℕ) (hF : F 1 = 1) (hFa : 0 < F a)
    (hthreshold : currentThreshold n (Fintype.card V) K T a F ≤ F (a+1))
    {W : Type*} [Fintype W] [Nonempty W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (d : ℕ) (hd : (budget n (Fintype.card V) K T a (F a)).D ≤ d)
    (hmax : ∀ v, G.degree v ≤ K*d)
    (hlarge : Fintype.card W*d^(a+1) ≤ T*(univ.filter (Bad G F (a+1))).card) :
    Nonempty (Copy (envelope σ n) G) := by
  let m := Fintype.card V
  let b := budget n m K T a (F a)
  have hAp : 0 < b.A := budget_A_pos n m K T a (F a) hK hT hFa
  have hdpos : 0 < d := lt_of_lt_of_le (budget_D_pos n m K T a (F a)) hd
  have hΔ : 0 < K*d := Nat.mul_pos hK hdpos
  have hth : a^2*(4*(2*b.S)*(a+2)^a+1)*previousProduct F (a+1) ≤ F (a+1) := by
    have hh := hthreshold
    change 1+a^2*(4*(2*b.S)*(a+2)^a+1)*previousProduct F (a+1) ≤ F (a+1) at hh
    omega
  obtain ⟨H⟩ := extract_rich G F hF a K T d b.R b.S b.A ha hK hT hdpos
    (budget_S_pos n m K T a (F a)) hFa hmax le_rfl
    (budget_prefix_cost n m K T a (F a)) hth hlarge
  obtain ⟨Z⟩ := exists_fan H hΔ hmax b.M (fanDepth a (n-a))
    (budget_reservoir n m K T a (F a)) (fanDepth_bounds a (n-a) ha).1 (fanDepth_bounds a (n-a) ha).2
  have hdA : 2*b.A ≤ d := (budget_degree_margin n m K T a (F a)).trans hd
  obtain ⟨C⟩ := fan_relation (N := b.N) (Λ := b.Λ) Z ha hAp hK
    (budget_Λ_pos n m K T a (F a)) (budget_R_le_S n m K T a (F a)) hmax hdA
    le_rfl (budget_tail_margin n m K T a (F a)) (budget_restore_margin n m K T a (F a))
  have hlen : n-a+(a+1) = n+1 := by omega
  have C' : FanRelation Z (n+1) b.Λ (2*(2*b.A*K)) := by simpa only [hlen] using C
  have hM : 2*(2*(2*b.A*K))*m ≤ b.M := by
    change 2*(2*(2*b.A*K))*m ≤ 4*(2*b.A*K)*m
    exact le_of_eq (by ring)
  have hright : b.Xmin ≤ Z.right.card := by
    have hsize := Z.right_size
    have hcut : b.A*(b.Xmin+2) < d := (budget_right_margin n m K T a (F a)).trans_le hd
    nlinarith
  have hX : 2*(2*(2*b.A*K))*m*2^b.M ≤ Z.right.card := by
    apply le_trans _ hright
    change 2*(2*(2*b.A*K))*m*2^b.M ≤ 4*(2*b.A*K)*m*2^b.M
    exact le_of_eq (by ring)
  exact relation_contains σ n b.Λ (2*(2*b.A*K)) hm (by positivity) C' hM hX
    (budget_copy_margin n m K T a (F a))

end Erdos571.SplitApex.Forcing
