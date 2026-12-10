import Submission.Proof.WindowMovieLedger
import Submission.Proof.WindowMovieAccount
import Submission.Proof.VerticalCutPair

/-! Unconditional site-injective graph/graph/vertical chart bound. -/
namespace Research104.WindowMovie
noncomputable section
open Finset VerticalCut MesoPack
open scoped Classical
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 1200000

/-- The synchronized sweep, for every fixed rational graph degree, on the
actual closed atlas and nominated physical sites of `VerticalCut`. -/
theorem windowSweep (D : ℕ) : WindowSweep D := by
  intro η ep
  let U := uniform D
  have up : 1≤U := Nat.succ_le_succ (Nat.zero_le _)
  obtain ⟨B,big,buyB,tail⟩ := buy ep up
  refine ⟨B,pay B U,1,?_⟩; intro t _ tp s sp T C reg size F _ cost G count
  let W := t/B+1
  have bp : 0<B := big.le
  have wt : W≤t := Nat.div_lt_self tp big
  let S (i) := (schedule F G i (B := B) (W := W) (Nat.succ_pos _) (Nat.lt_mul_div_succ t bp).le).some
  obtain ⟨H,capH,hit⟩ := tickets_exist C
  let Z (i) := (deliver reg (S i) H hit B tp wt).some
  obtain ⟨marks,namesN,starts,cutSum,pairs,seams⟩ := ledger S H capH size cost count
  let n := t*s^2; let r := s^2
  let E : ℝ := ∑ i,(cutFee D (F.d i) (F.L i):ℝ)
  let P : ℝ := ∑ i,∑ j,((S i).P.tickets H j:ℝ)
  let I : ℝ := ∑ i,(issueFee (F.d i) (F.L i):ℝ)
  let J : ℝ := ∑ i,(Fintype.card (S i).Key:ℝ)
  let N : ℝ := Fintype.card (Name C)
  let m : ℝ := ∑ i,((F.safe i).card:ℝ)
  let bins : ℝ := ∑ i,∑ k,(((Z i).part k).card:ℝ)
  let vis : ℝ := ∑ i,∑ k,((names C ((Z i).part k)).card:ℝ)
  have mass : m≤bins+2*(W:ℝ)*N*E+4*P/t+2*m*Real.exp (-(B:ℝ))+4*J := by
    have h := sum_le_sum (s := univ) (fun i _ ↦ (Z i).mass)
    simp only [Nat.cast_mul,Nat.cast_ofNat,sum_add_distrib,←sum_div,←sum_mul,←mul_sum] at h
    dsimp only [m,bins,N,E,P,J]; linarith only [h]
  have visits : vis≤4*(J*(N+1)+3*P/t+36*I*t) := by
    have h := sum_le_sum (s := univ) (fun i _ ↦ (Z i).visits)
    simp only [sum_add_distrib,←sum_div,←sum_mul,←mul_sum] at h; exact h
  have wr : (W:ℝ)≤(t:ℝ)/B+1 := by
    dsimp only [W]; push_cast; apply add_le_add_left; apply (le_div_iff₀ (Nat.cast_pos.mpr bp)).mpr; exact_mod_cast Nat.div_mul_le_self t B
  have rp : 1≤r := Nat.pow_pos sp
  have np : 1≤n := Nat.mul_pos tp rp
  have result := account (η := η) (t := (t:ℝ)) (r := (r:ℝ)) (n := (n:ℝ)) (U := (U:ℝ)) (B := (B:ℝ))
    (Nat.cast_pos.mpr tp) (by exact_mod_cast rp) (Nat.cast_pos.mpr bp) (by exact_mod_cast up) (by exact_mod_cast np) (by dsimp only [n,r]; push_cast; rfl)
    buyB tail (Real.exp_nonneg _) (Nat.cast_nonneg W) wr (Nat.cast_nonneg _) (show N≤2*(n:ℝ) by dsimp only [N]; exact_mod_cast namesN)
    (show J≤(B:ℝ)*U*r by dsimp only [J]; exact_mod_cast starts) (show 0≤E by dsimp only [E]; positivity) (show E≤(U:ℝ)*r by dsimp only [E]; exact_mod_cast cutSum)
    (show P≤(U:ℝ)*(n:ℝ)^2 by dsimp only [P]; exact_mod_cast pairs) (show I≤(U:ℝ)*(r:ℝ)^2 by dsimp only [I]; exact_mod_cast seams) (show m≤(n:ℝ)^2 by dsimp only [m]; exact_mod_cast marks) mass visits
  let Key := Σ i,(Z i).Key
  let part (u : Key) := (Z u.1).part u.2
  let home (u : Key) : F.Index G := ⟨u.1,(Z u.1).home u.2⟩
  let e := (Fintype.equivFin Key).symm
  have apart (u v : Key) (ne : u≠v) : Disjoint (part u) (part v) := by
    obtain ⟨i,k⟩ := u; obtain ⟨j,l⟩ := v; by_cases eq : i=j
    · subst j; exact (Z i).apart k l (fun E ↦ ne (congrArg (Sigma.mk i) E))
    · apply disjoint_left.mpr; intro z h h'
      have hi := ((Z i).placed k z h).1; have hj := ((Z j).placed l z h').1
      exact disjoint_left.mp (F.separate i j eq) (mem_filter.mp (mem_filter.mp hi).2).1 (mem_filter.mp (mem_filter.mp hj).2).1
  have sumPart : (∑ k,((part (e k)).card:ℝ))=bins := (e.sum_comp (fun k ↦ ((part k).card:ℝ))).trans (Fintype.sum_sigma _)
  have sumVisits : (∑ k,((names C (part (e k))).card:ℝ))=vis := (e.sum_comp (fun k ↦ ((names C (part k)).card:ℝ))).trans (Fintype.sum_sigma _)
  refine ⟨⟨Fintype.card Key,home ∘ e,part ∘ e,fun u v ne ↦ apart _ _ (e.injective.ne ne),fun k ↦ (Z (e k).1).placed (e k).2,?_,fun k ↦ (Z (e k).1).cap (e k).2,?_⟩⟩
  · change m≤(∑ k,((part (e k)).card:ℝ))+η*(n:ℝ)^2+(pay B U:ℝ)*n*r
    simpa only [sumPart,pay,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using result.1
  · have le : (∑ k,((names C (part (e k))).card:ℝ)) ≤ ((pay B U*n*r:ℕ):ℝ) := by
      rw [sumVisits]; simpa only [pay,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using result.2
    exact_mod_cast le

/-- Requested quadratic specialization, with no roster, sampler or geometry premise. -/
theorem windowSweep_two : VerticalCut.WindowSweep 2 := windowSweep 2

/-- Static graph/graph/vertical estimate on distinct physical sites. Only
the *pair* of chart coordinates is assumed to distinguish the sites. -/
theorem chart_little (D : ℕ) (ε : ℝ) (hp : 0<ε) : ∃ N : ℕ, ∀ n≥N, ∀ {T : Table} (_ : Chart T D),
    T.pins.card≤n → (T.sites.card:ℝ)≤ε*(n:ℝ)^2 := chart_little_of_windows (windowSweep D) ε hp

theorem pairInput : PlaceAnti.PairInput := pairInput_of_windows windowSweep_two
end
end Research104.WindowMovie
