import Submission.Proof.Curve17
import Submission.Proof.Sample21
/-! Complete finite implication from prime-weighted line witnesses on a graph to a small
catalog of actual rational affine lines, except for a power-saving number of points.
Works with different witnessing primes at each point and has no asymptotic hypotheses. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Cloud17
open Finset Polynomial Curve17
open scoped Polynomial
noncomputable section

lemma exceptional_union (S : Finset Pt) (L M : Finset ℚ[X]) :
    exceptional S (L∪M)=exceptional (exceptional S L) M := by
  ext t; simp only [mem_exceptional,mem_union,or_imp,forall_and]; tauto

private lemma peel (S : Finset Pt) (C K:ℕ)
    (step:∀A⊆S,∃L:Finset ℚ[X],L.card≤C ∧ (∀l∈L,l.natDegree≤1) ∧ (exceptional A L).card ≤ A.card/2+K) :
    ∃L:Finset ℚ[X], L.card≤(Nat.log 2 S.card+1)*C ∧ (∀l∈L,l.natDegree≤1) ∧ (exceptional S L).card≤2*K := by
  classical
  have H (n:ℕ) : ∃L:Finset ℚ[X], L.card≤n*C ∧ (∀l∈L,l.natDegree≤1) ∧ (exceptional S L).card≤S.card/2^n+2*K := by
    induction n with
    | zero =>
      refine ⟨∅,by simp,by simp,?_⟩
      have sub : exceptional S ∅⊆S := fun _ h=>(mem_exceptional.mp h).1
      simpa using (card_le_card sub).trans (Nat.le_add_right _ (2*K))
    | succ n ih =>
      obtain ⟨L,hL,hk,he⟩:=ih
      obtain ⟨M,hM,hh,hO⟩:=step (exceptional S L) (fun _ h=>(mem_exceptional.mp h).1)
      refine ⟨L∪M,(card_union_le ..).trans (by rw [Nat.succ_mul]; omega),?_,?_⟩
      · intro l hl; exact (mem_union.mp hl).elim (hk l) (hh l)
      · rw [exceptional_union]
        apply hO.trans
        have hdiv := Nat.div_le_div_right (c:=2) he
        rw [Nat.add_mul_div_left _ _ (by decide : 0<2),Nat.div_div_eq_div_mul,←pow_succ] at hdiv
        omega
  obtain ⟨L,hL,hh,he⟩:=H (Nat.log 2 S.card+1)
  exact ⟨L,hL,hh,by simpa [Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide : 1<2) S.card)] using he⟩

/-- Uniform bound combining the sampled interpolation and elementary p-adic point count.
For bidegree `D` and `N≤B³`, a row-specific prime total `T` sufficing to dominate the catalog
cost forces `O(D² log |S|)` lines and `O(k+D⁴B²)` off-line exceptions. -/
theorem witness_lines {B N D k : ℕ} (hB:10^9 ≤ B) (dB:D≤B) (nB:N≤B^3) (n1:1≤N)
    (k0:0<k) (kd:2*k≤(D+1)^2)
    (S:Finset Pt) (hx:Set.InjOn (Prod.fst : Pt→ℤ) (S:Set Pt))
    (box:∀s∈S,s.1.natAbs≤N ∧ s.2.natAbs≤N)
    (Q:Finset ℕ) (hp:∀p∈Q,p.Prime) (tag:ℕ→Pt→ℕ) (cat:ℕ→Finset ℕ) (r:(p:ℕ)→ZMod p)
    (hi:∀p∈Q,∀s∈S,tag p s∈cat p → (s.2 : ZMod p)=r p-(tag p s : ZMod p)*s.1)
    (T:ℝ) (hit: ∀s∈S,T≤∑p∈Q, if tag p s∈cat p then Real.log p else 0)
    (pos : Real.log (((D+1:ℝ)^2*(N:ℝ)^(2*D))^2) < T)
    (price: 2*(∑p∈Q,(cat p).card*(2*D+1:ℝ)*Real.log p) ≤
      (k+1:ℝ)*(T-Real.log (((D+1:ℝ)^2*(N:ℝ)^(2*D))^2))) :
    ∃L:Finset ℚ[X],L.card≤(Nat.log 2 S.card+1)*D^2 ∧ (∀l∈L,l.natDegree≤1) ∧
      (exceptional S L).card ≤ 2*(k+D+144*D^2*(1+2*D)*(D+1)*B^2) := by
  classical
  apply peel S (D^2)
  intro A hA
  by_cases ks:k≤A.card
  case neg =>
    refine ⟨∅,by simp,by simp,?_⟩
    have sub : exceptional A ∅⊆A := fun _ h=>(mem_exceptional.mp h).1
    apply (card_le_card sub).trans; omega
  case pos =>
    have ab {s:Pt} (h:s∈S) : |s.1|≤(N:ℤ) ∧ |s.2|≤(N:ℤ) := by
      rw [←Int.natCast_natAbs,←Int.natCast_natAbs]; exact_mod_cast box s h
    obtain ⟨c,hc,hcsize,hcap⟩:= Sample21.curve_capture (V:=Pt) Prod.fst Prod.snd A k0 ks kd
      (by exact_mod_cast n1 : 1≤(N:ℤ)) (fun _ h=>ab (hA h)) Q hp tag cat r
      (fun p hp s hs=>hi p hp s (hA hs)) T (fun _ h=>hit _ (hA h))
    let nonz:=A.filter (fun s=>Sample21.pol c s.1 s.2≠0)
    let Z:=A.filter (fun s=>Sample21.pol c s.1 s.2=0)
    let g := T-Real.log (((D+1:ℝ)^2*(N:ℝ)^(2*D))^2)
    let P := (k+1:ℝ)*g
    let qcost := ∑p∈Q,(cat p).card*(2*D+1:ℝ)*Real.log p
    have P0:0<P := mul_pos (by positivity) (sub_pos.mpr pos)
    have cap : nonz.card * P ≤ (A.card-k:ℕ)*qcost := by
      push_cast at hcap
      change _≤_*(∑p∈Q,_) at hcap
      dsimp only [P,g,nonz,qcost]; linarith only [hcap]
    have hqcost : 0≤qcost := sum_nonneg (fun p h=>mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (hp p h).one_le)))
    have h2 : 2*(nonz.card:ℝ)*P ≤ A.card*P := by
      calc _ = 2*((nonz.card:ℝ)*P) := by ring
           _ ≤ 2*(((A.card-k:ℕ):ℝ)*qcost) := (mul_le_mul_of_nonneg_left cap (by norm_num))
           _ ≤ 2*((A.card:ℝ)*qcost) := by gcongr; exact_mod_cast Nat.sub_le ..
           _ = (A.card:ℝ)*(2*qcost) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left price (by positivity)
    have hb : nonz.card ≤ A.card/2 := Nat.le_div_iff_mul_le (by decide) |>.mpr (by
      rw [Nat.mul_comm]; exact_mod_cast le_of_mul_le_mul_right h2 P0)
    have ch (i) : (c i).natAbs≤(D+1)^2*N^(2*D) := by
      have hh : ((c i).natAbs:ℤ)≤(D+1:ℤ)^2*(N:ℤ)^(2*D) := by rw [Int.natCast_natAbs]; exact hcsize i
      exact_mod_cast hh
    have zS : Z⊆S := (filter_subset ..).trans hA
    obtain ⟨L,hL,ha,he⟩:=box_lines hB dB nB c hc ch Z (hx.mono zS) (fun s h=>box s (zS h))
      (fun _ h=>by simpa only [Sample21.pol,mul_assoc] using (mem_filter.mp h).2)
    have sub : exceptional A L ⊆ nonz ∪ exceptional Z L := by
      intro s hs; obtain ⟨ha,ho⟩:=mem_exceptional.mp hs
      by_cases h:Sample21.pol c s.1 s.2=0
      · exact mem_union_right _ (mem_exceptional.mpr ⟨mem_filter.mpr ⟨ha,h⟩,ho⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨ha,h⟩)
    exact ⟨L,hL,ha,((card_le_card sub).trans (card_union_le ..)).trans (by omega)⟩

end
end Erdos970.Cloud17
