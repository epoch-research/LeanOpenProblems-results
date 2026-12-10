import Submission.Compiler713.OpenHubs

/-! # Quantitative open-pair bound with threshold strictly greater than 14
Only integer parameters occur. At a site of X the requirement is
`(14Q+1)n ≤ Q*d(p)^2`, for any fixed positive reciprocal precision Q.
-/

open SimpleGraph Finset
open scoped Classical
namespace Compiler713
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev wholeTail (R : ℕ) := ∑ p∈(univ : Finset (V×V)).filter (fun p => p.1≠p.2 ∧ R≤co G p),co G p

private theorem offdiag_sum (W : Finset V) :
    (∑ p∈W.offDiag,co G p) + (∑ l∈W,G.degree l) = energy G W := by
  classical
  let r (a b : V) := a≠b
  have he (U : Finset V) : U.offDiag = pairSet r U U := by ext ⟨a,b⟩; simp [pairSet,r,and_assoc]
  rw [he W,show (∑ p∈pairSet r W W,co G p)=_ from pair_wedge G r W,←sum_in_degree,←sum_add_distrib]
  apply sum_congr rfl; intro l _
  rw [←he,offDiag_card,pow_two]
  let k := (inSet G W l).card
  change k*k-k+k=k*k
  obtain he|hp := Nat.eq_zero_or_pos k
  · simp [he]
  · exact Nat.sub_add_cancel (Nat.le_mul_of_pos_right _ hp)

theorem energy_parts (W : Finset V) {R Δ : ℕ} (hΔ : ∀v,G.degree v≤Δ) :
    energy G W ≤ 14*W.card^2 + Δ*W.card + R*(pairSet (fun a b => a≠b ∧ 15≤(common G a b).card) W W).card + wholeTail G R := by
  classical
  let E := W.offDiag
  let U := pairSet (fun x y => x≠y ∧ 15≤(common G x y).card) W W
  let T := (univ : Finset (V×V)).filter (fun p => p.1≠p.2 ∧ R≤co G p)
  have one (p) (hp:p∈E) : co G p ≤ 14+(if p∈U then R else 0)+(if p∈T then co G p else 0) := by
    obtain ⟨ha,hb,hne⟩ := mem_offDiag.mp hp
    by_cases hh:R≤co G p
    · simp [show p∈T from mem_filter.mpr ⟨mem_univ _,hne,hh⟩]
    · by_cases hc:15≤co G p
      · simp only [show p∈U from mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hne,hc⟩,ite_true]
        omega
      · omega
  have h := sum_le_sum one
  rw [sum_add_distrib,sum_add_distrib,←sum_filter,←sum_filter] at h
  have hU : (E.filter (·∈U)).card ≤ U.card := card_le_card fun _ hp => (mem_filter.mp hp).2
  have hT : (∑ p∈E.filter (·∈T), co G p) ≤wholeTail G R := sum_le_sum_of_subset (fun _ hp => (mem_filter.mp hp).2)
  have hW : E.card≤W.card^2 := by simp [E,offDiag_card,pow_two]
  have hd : (∑ l∈W,G.degree l) ≤Δ*W.card := calc
    _ ≤ ∑ _l∈W,Δ := sum_le_sum fun l _ => hΔ l
    _ = _ := by simp [Nat.mul_comm]
  simp only [sum_const,Nat.nsmul_eq_mul] at h
  rw [←offdiag_sum]
  change _ ≤ 14*W.card^2+Δ*W.card+R*U.card+wholeTail G R
  nlinarith [Nat.mul_le_mul_right 14 hW,Nat.mul_le_mul_right R hU]

theorem energy_of_high_degrees (W : Finset V) (hn : 0<Fintype.card V) {Q : ℕ}
    (hd : ∀p∈W,(14*Q+1)*Fintype.card V≤Q*(G.degree p)^2) :
    (14*Q+1)*W.card^2≤Q*energy G W := by
  classical
  obtain he|hpos := W.eq_empty_or_nonempty
  · simp [he]
  obtain ⟨p,hp,hm⟩ := W.exists_min_image (fun v => G.degree v) hpos
  have low : G.degree p * W.card ≤ ∑ l,(inSet G W l).card := calc
    _ = ∑ _v∈W,G.degree p := by simp [Nat.mul_comm]
    _ ≤ ∑ v∈W,G.degree v := sum_le_sum hm
    _ = _ := (sum_in_degree G W).symm
  have cs : (∑ l,(inSet G W l).card)^2 ≤ Fintype.card V * energy G W :=
    by simpa using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun l : V => (inSet G W l).card)
  apply Nat.le_of_mul_le_mul_left _ hn
  calc
    _ = ((14*Q+1)*Fintype.card V)*W.card^2 := by ring
    _ ≤ (Q*(G.degree p)^2)*W.card^2 := Nat.mul_le_mul_right _ (hd p hp)
    _ = Q*(G.degree p * W.card)^2 := by ring
    _ ≤ Q*(Fintype.card V*energy G W) := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left low 2).trans cs)
    _ = _ := by ring

namespace Bare

def openB (K : ℕ) := 2*(4*K)^8

def openM (K D Q : ℕ) := 8*Q*(openB K)^2*D^2

def openR (K D Q : ℕ) := 20000*(openM K D Q)^8

def openCut (K D Q : ℕ) := 8*K*(8+7*(8*K*D^2)) + 199*openB K +
  2*Q*(openB K)^2*(15+openR K D Q*(7*D^2+18))+1

set_option maxHeartbeats 2500000 in
/-- Finite universal theorem, including an arbitrary subset X of high-degree
ports. In an S-free bounded-Δ/√n host at most 1/K of all pairs into X are
open as soon as `openCut K D Q * (Δ+1) ≤ n`. All constants are independent
of the instance and the count has no o(1) placeholder. -/
theorem open_pairs_finite (free : S.Free G) {K D Q Δ : ℕ} (hK : 0<K) (hD : 0<D) (hQ : 0<Q)
    (hΔ : ∀x,G.degree x≤Δ) (maxD : Δ^2≤D^2*Fintype.card V)
    (room : openCut K D Q*(Δ+1)≤Fintype.card V) (X : Finset V)
    (hd : ∀ p∈X, (14*Q+1)*Fintype.card V ≤ Q*(G.degree p)^2) :
    K*(∑ p∈X,(incoming G p).card) < (Fintype.card V)^2 := by
  classical
  let n := Fintype.card V
  let B := openB K
  let M := openM K D Q
  let R := openR K D Q
  let D₀ := 15+R*(7*D^2+18)
  have hB : 0<B := by dsimp [B,openB]; positivity
  have hM : 0<M := by dsimp [M,openM]; positivity
  have cut1 : 8*K*(8+7*(8*K*D^2)) ≤ openCut K D Q := by dsimp [openCut]; omega
  have cut2 : 199*B ≤ openCut K D Q := by dsimp [openCut,B]; omega
  have cut3 : 2*Q*B^2*D₀+1 ≤ openCut K D Q := by dsimp [openCut,B,D₀,R]; omega
  have h3 := (Nat.mul_le_mul_right (Δ+1) cut3).trans room
  change (2*Q*B^2*D₀+1)*(Δ+1)≤n at h3
  have hn : 0<n := by nlinarith
  have le1 := (Nat.mul_le_mul_right (Δ+1) cut1).trans room
  have room1 : 8*K*(7+Δ+7*(8*K*D^2)*Δ)≤n := by
    change _≤n at le1; apply Nat.le_trans _ le1
    rw [Nat.mul_assoc (8*K) (8+7*(8*K*D^2)) (Δ+1)]; apply Nat.mul_le_mul_left
    nlinarith only [Nat.zero_le Δ,Nat.zero_le (8*K*D^2)]
  by_contra! dense
  obtain ⟨π,U,hux,hu,ok⟩ := dense_safe_pool G hD hn maxD hΔ room1 X dense
  obtain ⟨W,hwu,hw,hsmall⟩ := safe_pool_obstruction G free hΔ π U ok
  have hclose : n≤B*W.card := by
    have hdel := (Nat.mul_le_mul_right (Δ+1) cut2).trans room
    change _≤n at hdel; change n≤_ at hu
    dsimp only [B,openB] at hdel ⊢
    nlinarith [Nat.mul_le_mul_left ((4*K)^8) hw]
  have cen := energy_of_high_degrees G W hn (Q:=Q) (fun p hp => hd p (hux (hwu hp)))
  have high := energy_parts G W (R:=R) hΔ
  have tail := integer_tail G free hΔ hM (show 20000*M^8≤R by rfl)
  change M*wholeTail G R≤_ at tail
  have vol : (∑ v,G.degree v)≤n*Δ := calc
    _ ≤ ∑ _v:V,Δ := sum_le_sum fun v _ => hΔ v
    _ = _ := by simp [n]
  have hT := tail.trans (Nat.mul_le_mul_left _ vol)
  let big := (pairSet (fun a b => a≠b ∧ 15≤(common G a b).card) W W).card
  change _ ≤ 14*W.card^2+Δ*W.card+R*big+wholeTail G R at high
  change big ≤ _ at hsmall
  have hvar : W.card^2 ≤ Q*(Δ*W.card+R*big+wholeTail G R) := by nlinarith [Nat.mul_le_mul_left Q high]
  have wn : W.card≤n := W.card_le_univ
  have k3 : Δ^3 ≤ D^2*n*Δ := by nlinarith [Nat.mul_le_mul_right Δ maxD]
  have sweep : big ≤ (7*D^2+18)*n*Δ := by nlinarith [Nat.mul_le_mul_left Δ wn]
  have Mform : M=8*Q*B^2*D^2 := rfl
  have combine : M*W.card^2 ≤ Q*(M*D₀*n*Δ + 4*D^2*n^2) := by
    calc
      _ ≤ M*(Q*(Δ*W.card+R*big+wholeTail G R)) := Nat.mul_le_mul_left _ hvar
      _ = Q*(M*(Δ*W.card)+M*R*big+M*wholeTail G R) := by ring
      _ ≤ Q*(M*(Δ*n)+M*R*((7*D^2+18)*n*Δ)+(4*Δ+14*M)*(n*Δ)) := by gcongr
      _ ≤ _ := by
        apply Nat.mul_le_mul_left; dsimp only [D₀]; nlinarith [Nat.mul_le_mul_right n maxD]
  have approx := Nat.pow_le_pow_left hclose 2
  have cn : M*n^2 ≤ Q*B^2*M*D₀*n*Δ + 4*Q*B^2*D^2*n^2 := calc
    _ ≤ M*(B*W.card)^2 := Nat.mul_le_mul_left _ approx
    _ = B^2*(M*W.card^2) := by ring
    _ ≤ _ := (Nat.mul_le_mul_left (B^2) combine).trans_eq (by ring)
  have ss : M*n^2 ≤ 2*Q*B^2*M*D₀*n*Δ := by nlinarith [show M*n^2=8*Q*B^2*D^2*n^2 by rw [Mform]]
  have bound : n ≤ 2*Q*B^2*D₀*Δ := Nat.le_of_mul_le_mul_left (c:=M*n) (by convert ss using 1 <;> ring) (by positivity)
  nlinarith

/-- Quantified `n→∞` interface: for each fixed max-degree/density precision
there is one ambient-order lower cutoff, with no hypothesis on the other
endpoint, no change of the constants along the host sequence. -/
theorem open_pairs_eventual (K D Q : ℕ) (hK : 0<K) (hD : 0<D) (hQ : 0<Q) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      S.Free G → N≤Fintype.card V → ∀ (Δ : ℕ), (∀v,G.degree v≤Δ) → Δ^2≤D^2*Fintype.card V →
      ∀ X : Finset V, (∀p∈X,(14*Q+1)*Fintype.card V ≤ Q*(G.degree p)^2) →
        K*(∑ p∈X,(incoming G p).card)<(Fintype.card V)^2 := by
  let C := openCut K D Q
  refine ⟨2*C^2*(D^2+1)+1,?_⟩
  intro V _ _ G _ free hn Δ hΔ maxD X hd
  apply open_pairs_finite G free hK hD hQ hΔ maxD ?_ X hd
  let n := Fintype.card V
  change _ ≤ n at hn; change _ ≤ D^2*n at maxD; change C*(Δ+1) ≤ n
  apply Nat.mul_self_le_mul_self_iff.mp
  have hsq : (Δ+1)^2 ≤2*(Δ^2+1) := by
    cases Δ with
    | zero => decide
    | succ d => nlinarith only [Nat.zero_le (d*d)]
  have hsum : 2*(Δ^2+1)≤2*(D^2+1)*n := by nlinarith
  nlinarith [Nat.mul_le_mul_left (C^2) (hsq.trans hsum), Nat.mul_le_mul_right n hn]

end Bare
end Compiler713
