import Submission.Erdos713.TwinBalls
import Submission.Erdos713.MetricClasses

/-! Uniform estimates for class extraction at integral power scales. -/

open Finset SimpleGraph
open scoped BigOperators
set_option maxHeartbeats 1000000
namespace Lac713
namespace TwinClasses

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] (Q : V → V → Finset V)

private lemma mul_div_upper {M A B S : ℕ} (hp : 0<B) (h : M*A ≤ S*B) : M*(A/B) ≤ S := by
  exact Nat.le_of_mul_le_mul_right (calc
    _ = M*(A/B * B) := by ring
    _ ≤ M*A := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ ≤ _ := h) hp

/-- Scaled lower/upper ball estimates. The smaller radius is `4*M^18*v`, the larger
one is eight times that. The loss bounds are normalized with no rounded real powers. -/
theorem scaled_balls {M u v t D K : ℕ} (hM : 100 ≤ M) (_hu : 0<u) (hv : 0<v)
    (ht : t = M^20*u) (hD : D=M^20*v)
    (hhi : ∀ x, G.degree x ≤ D+M^8*v)
    (hdeg : Fintype.card V * D ≤ (∑ y, G.degree y) + Fintype.card V * (M^8*v))
    (hfail : (∑ y, TwinBalls.failures G Q t (M^12*u) y) ≤
      Fintype.card V * D * (M^8*v))
    (hK : 2*K≤D) (hHeavy : ∀ y, ∀ x ∈ G.neighborFinset y, ∀ z ∈ G.neighborFinset x,
      K ≤ (TwinBalls.common G y z).card → z ∈ Q y x) :
    ∃ Y : Finset V, M*(Fintype.card V - Y.card) ≤ 4*Fintype.card V ∧
      ∀ y ∈ Y, t ≤ (TwinBalls.ball G y (4*(M^18*v))).card + 16*(M^19*u) ∧
        (TwinBalls.ball G y (32*(M^18*v))).card ≤ t+64*(M^19*u) := by
  classical
  let n := Fintype.card V
  let e := M^8*v
  let w := M^15*v
  let Dlo := D-w
  let r := M^18*v
  let s := M^12*u
  let b := M^19*u
  have hMp : 0<M := by omega
  have hM1 : 1 ≤ M := by omega
  have hpw {i j : ℕ} (h : i≤j) : M^i ≤ M^j := Nat.pow_le_pow_right hMp h
  have he : 0<e := by dsimp [e]; positivity
  have hw : 0<w := by dsimp [w]; positivity
  have hr : 0<r := by dsimp [r]; positivity
  have hbase (i : ℕ) : 100*M^i ≤ M^(i+1) := by rw [pow_succ]; nlinarith [Nat.mul_le_mul_right (M^i) hM]
  have hew : e≤w := Nat.mul_le_mul_right _ (hpw (by decide : 8≤15))
  have hwr : w≤r := Nat.mul_le_mul_right _ (hpw (by decide : 15≤18))
  have hrD : 100*r≤D := by
    rw [hD]; dsimp [r]; rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ ((hbase 18).trans (hpw (by decide : 18+1≤20)))
  have hloD : Dlo+w=D := Nat.sub_add_cancel (by omega)
  have hlow : w<Dlo := by omega
  have hreg : Dlo ≤ D+e := by omega
  have hK' : K+32*r ≤ Dlo := by omega
  have hball := TwinBalls.ball_estimates G Q (r:=r) (t:=t) (s:=s) (w:=w) (R:=32*r)
    hhi hreg hlow hK' hHeavy
  obtain ⟨Y,hcover,hballs⟩ := hball
  let deficit := n*(D+e) - ∑ y, G.degree y
  have defle : deficit ≤ 2*n*e := by
    have : n*(D+e) = n*D+n*e := by ring
    change n*D ≤ _ +n*e at hdeg
    dsimp only [deficit]; rw [this]; apply Nat.sub_le_of_le_add
    nlinarith only [hdeg]
  have den1 : D+e-Dlo+1 = w+e+1 := by omega
  have MexE : M*e ≤ w := by
    dsimp only [e,w]; rw [← mul_assoc, ← pow_succ']; exact Nat.mul_le_mul_right _ (hpw (by decide))
  have loss1 : M*(deficit/(D+e-Dlo+1)) ≤ 2*n := by
    apply mul_div_upper (by omega)
    calc
      M*deficit ≤ M*(2*n*e) := Nat.mul_le_mul_left _ defle
      _ = 2*n*(M*e) := by ring
      _ ≤ 2*n*(D+e-Dlo+1) := Nat.mul_le_mul_left _ (by omega)
  have lossp : M*(∑ y, TwinBalls.failures G Q t s y) ≤ n*(Dlo*w+1) := by
    calc
      _ ≤ M*(n*D*e) := Nat.mul_le_mul_left _ hfail
      _ = n*(D*(M*e)) := by ring
      _ ≤ n*(Dlo*w+1) := by
        apply Nat.mul_le_mul_left
        calc
          D*(M*e) ≤ 2*Dlo*(M*e) := Nat.mul_le_mul_right _ (by omega)
          _ = Dlo*(2*M*e) := by ring
          _ ≤ Dlo*w := by
            apply Nat.mul_le_mul_left
            have hz : 2*M*M^8 ≤ M^15 := by
              have hz := (hbase 9).trans (hpw (by decide : 9+1≤15))
              calc
                _ = 2*M^9 := by ring
                _ ≤ 100*M^9 := Nat.mul_le_mul_right _ (by decide)
                _ ≤ _ := hz
            simpa only [e,w,mul_assoc] using Nat.mul_le_mul_right v hz
          _ ≤ _ := by omega
  have loss2 := mul_div_upper (show 0<Dlo*w+1 by omega) lossp
  change n ≤ Y.card + deficit/(D+e-Dlo+1) + (∑ y, TwinBalls.failures G Q t s y)/(Dlo*w+1) at hcover
  refine ⟨Y, ?_, ?_⟩
  · have hh : n - Y.card ≤ deficit/(D+e-Dlo+1) + (∑ y, TwinBalls.failures G Q t s y)/(Dlo*w+1) := by
      apply Nat.sub_le_of_le_add
      simpa only [add_assoc,add_comm,add_left_comm] using hcover
    have hc := Nat.mul_le_mul_left M hh
    rw [mul_add] at hc
    change M*(n-Y.card) ≤ 4*n; omega
  intro y hy
  obtain ⟨_, hl, hupp⟩ := hballs y hy
  let B := (TwinBalls.ball G y (32*r)).card
  change B*(Dlo-w-32*r) ≤ (t+s)*(D+e) at hupp
  have sm : s≤b := Nat.mul_le_mul_right _ (hpw (by decide : 12≤19))
  have tm : t=M*b := by rw [ht]; dsimp [b]; ring
  have rm : D=M^2*r := by rw [hD]; dsimp [r]; ring
  have sw : M^3*s ≤ t := by
    rw [ht]; dsimp [s]; rw [← mul_assoc, ← pow_add]; exact Nat.mul_le_mul_right _ (hpw (by decide))
  have wr : M^3*w=r := by dsimp [w,r]; ring
  have dr : D*s ≤ b*r := by
    rw [hD]; dsimp [s,b,r]
    calc
      M^20*v*(M^12*u) = M^32 * (u*v) := by ring
      _ ≤ M^37 * (u*v) := Nat.mul_le_mul_right _ (hpw (by decide))
      _ = _ := by ring
  have wt : w*t ≤ b*r := by
    rw [ht]; dsimp [w,b,r]
    calc
      M^15*v*(M^20*u) = M^35 * (u*v) := by ring
      _ ≤ M^37*(u*v) := Nat.mul_le_mul_right _ (hpw (by decide))
      _ = _ := by ring
  have bst : b ≤ t := by rw [ht]; dsimp [b]; exact Nat.mul_le_mul_right _ (hpw (by decide))
  have hnum : (D+e)*s+w*(t+s) ≤ 4*b*r := by
    have h1 := Nat.mul_le_mul_right s (show D+e ≤ 2*D by omega)
    have h2 := Nat.mul_le_mul_left w (show t+s ≤ 2*t by omega)
    nlinarith only [h1,h2,dr,wt]
  have hdv : ((D+e)*s+w*(t+s))/(r+1) ≤ 4*b := by
    apply Nat.div_le_of_le_mul
    nlinarith only [hnum, Nat.zero_le b]
  have hsmall : 2*r+(D+e)-Dlo ≤ 4*r := by omega
  have hlcard : ((TwinBalls.ball G y (2*r+(D+e)-Dlo)).filter fun v => Dlo-r ≤ G.degree v).card ≤
      (TwinBalls.ball G y (4*r)).card := card_le_card fun z hz =>
    mem_filter.mpr ⟨mem_univ _,((mem_filter.mp (mem_filter.mp hz).1).2).trans hsmall⟩
  constructor
  · change t ≤ (TwinBalls.ball G y (4*r)).card + 16*b
    exact (hl.trans (add_le_add (add_le_add hlcard sm) hdv)).trans (by omega)
  change B ≤ t+64*b
  have hden : D-(Dlo-w-32*r) ≤ 34*r := by omega
  have hdel : (Dlo-w-32*r)+ (w+w+32*r) = D := by omega
  have hkey1 : (t+s)*(D+e) ≤ t*D + 3*b*D := by
    have h1 := Nat.mul_le_mul_right s (show D+e ≤ 2*D by omega)
    have h2 : t*e≤ b*D := by
      rw [tm]; have h3 := Nat.mul_le_mul_left b (MexE.trans (show w≤D by omega)); nlinarith only [h3]
    nlinarith only [h1,h2,Nat.mul_le_mul_right D sm]
  have hbL : t*(w+w+32*r) ≤ b*D := by
    rw [tm,rm]
    have h0 := Nat.mul_le_mul_left M (show w+w+32*r ≤ 34*r by omega)
    have h3 := Nat.mul_le_mul_right r (show 34*M ≤ M^2 by nlinarith [Nat.mul_le_mul_left M hM])
    have hz : M*(w+w+32*r) ≤ M^2*r := h0.trans (by nlinarith only [h3])
    have h4 := Nat.mul_le_mul_left b hz
    nlinarith only [h4]
  have hhalf : D ≤ 2*(Dlo-w-32*r) := by omega
  apply Nat.le_of_mul_le_mul_right (c:=Dlo-w-32*r) _ (by omega)
  calc
    _ ≤ t*D+3*b*D := hupp.trans hkey1
    _ ≤ (t+64*b)*(Dlo-w-32*r) := by
      have h1 := congrArg (t*·) hdel
      have h2 := Nat.mul_le_mul_left (4*b) hhalf
      nlinarith only [h1,h2,hbL]

omit [Fintype V] in
private lemma cut_triangle (A B C : Finset V) : (A\C).card ≤ (A\B).card+(B\C).card := by
  classical
  apply (card_le_card (t := (A\B) ∪ (B\C)) ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨ha,hc⟩ := mem_sdiff.mp hx
  by_cases hb : x ∈ B
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hb,hc⟩)
  · exact mem_union_left _ (mem_sdiff.mpr ⟨ha,hb⟩)

/-- Specialization with integral relative size errors; `M ≥ 100`, and `D,t` are
multiples of `M^20`. The loss is at most `4n/M`; class sizes are between
`(1-16/M)t` and `(1+64/M)t`, and each class diameter is at most `16D/M²`. -/
theorem scaled_classes {M u v t D K : ℕ} (hM : 100 ≤ M) (hu : 0<u) (hv : 0<v)
    (ht : t = M^20*u) (hD : D=M^20*v)
    (hhi : ∀ x, G.degree x ≤ D+M^8*v)
    (hdeg : Fintype.card V * D ≤ (∑ y, G.degree y) + Fintype.card V * (M^8*v))
    (hfail : (∑ y, TwinBalls.failures G Q t (M^12*u) y) ≤
      Fintype.card V * D * (M^8*v))
    (hK : 2*K≤D) (hHeavy : ∀ y, ∀ x ∈ G.neighborFinset y, ∀ z ∈ G.neighborFinset x,
      K ≤ (TwinBalls.common G y z).card → z ∈ Q y x) :
    ∃ I : Finset V, ∃ A : V → Finset V,
      M*(Fintype.card V-(I.biUnion A).card) ≤ 4*Fintype.card V ∧
      (∀ p ∈ I, ∀ q ∈ I, p≠q → Disjoint (A p) (A q)) ∧
      ∀ p ∈ I, (M-16)*t ≤ M*(A p).card ∧ M*(A p).card ≤ (M+64)*t ∧
        ∀ x ∈ A p, ∀ z ∈ A p, TwinBalls.dist G x z ≤ 16*(M^18*v) := by
  classical
  obtain ⟨Y,hsize,hy⟩ := scaled_balls G Q hM hu hv ht hD hhi hdeg hfail hK hHeavy
  let d (x y : V) := (TwinBalls.dist G x y : ℝ)
  let r := M^18*v
  let b := M^19*u
  have hd (x : V) : d x x = 0 := by simp [d,TwinBalls.dist]
  have hsym (x y : V) : d x y = d y x := by simp [d,TwinBalls.dist,add_comm]
  have htri (x y z : V) : d x z ≤ d x y + d y z := by
    dsimp only [d]
    dsimp only [TwinBalls.dist]
    exact_mod_cast (show _ + _ ≤ _ + _ + (_ + _) by
      have := cut_triangle (G.neighborFinset x) (G.neighborFinset y) (G.neighborFinset z)
      have := cut_triangle (G.neighborFinset z) (G.neighborFinset y) (G.neighborFinset x)
      omega)
  have bc (y : V) (k : ℕ) : classBall d univ (k : ℝ) y = TwinBalls.ball G y k := by
    ext z
    simp only [classBall,TwinBalls.ball,Finset.mem_filter,Finset.mem_univ,true_and,d,Nat.cast_le]
  have hlow : ∀ y ∈ Y, t-16*b ≤ (classBall d univ ((4*r:ℕ):ℝ) y).card := by
    intro y hyy
    rw [bc]; exact Nat.sub_le_of_le_add (hy y hyy).1
  have hupper : ∀ y ∈ Y, (classBall d univ (2*((4*r:ℕ):ℝ)) y).card ≤ t+64*b := by
    intro y hyy
    rw [show (2:ℝ)*((4*r:ℕ):ℝ) = ((8*r:ℕ):ℝ) by push_cast;ring,bc]
    exact (card_le_card (fun z hz => mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hz).2).trans
      (show 8*r≤32*r by omega)⟩)).trans (hy y hyy).2
  obtain ⟨I,_,A,hA,hdis,hcov⟩ := metricClasses univ Y (subset_univ _) d (r:=((4*r:ℕ):ℝ))
    (by positivity) hd hsym htri (t-16*b) (t+64*b) hlow hupper
  refine ⟨I,A,?_,hdis,?_⟩
  · have h : Y ⊆ I.biUnion A := fun y hy => mem_biUnion.mpr (hcov y hy)
    exact (Nat.mul_le_mul_left M (Nat.sub_le_sub_left (card_le_card h) _)).trans hsize
  intro p hp
  obtain ⟨_,_,_,hlo,hupp,hdia⟩ := hA p hp
  have htb : t=M*b := by rw [ht]; dsimp [b];ring
  have hml := Nat.mul_le_mul_left M hlo
  have hmu := Nat.mul_le_mul_left M hupp
  constructor
  · have h0 : (M-16)*t = M*(t-16*b) := by
      rw [htb,← Nat.sub_mul];ring
    rw [h0]; exact hml
  constructor
  · calc
      M*(A p).card ≤ M*(t+64*b) := hmu
      _ = (M+64)*t := by rw [htb];ring
  · intro x hx z hz
    have h := hdia x hx z hz
    rw [show (4:ℝ)*((4*r:ℕ):ℝ)=((16*r:ℕ):ℝ) by push_cast;ring] at h
    dsimp only [d] at h
    exact_mod_cast h

end TwinClasses
end Lac713
