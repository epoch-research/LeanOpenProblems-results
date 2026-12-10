import Submission.Proof.FiberSweepCritical
import Submission.Proof.FiberSweepLift
import Submission.Proof.PacketBlockDeriv

/-! Shared honest surface on a finite family of compact, good signed clips.
The input is an actual real polynomial in the straightened chart. The
certificate gives a cubic global list, including multiple exceptional points
over a base, and a point-determined least positive displacement. -/
namespace Research104.FiberSweep.Polar
noncomputable section
open MvPolynomial Set
open scoped Classical
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 600000

def shift (x : Point) (r : ℝ) : Point := Function.update x 3 (x 3+r)

def profile (x : Point) : P4 →+* Polynomial ℝ := eval₂Hom Polynomial.C
  (fun i => if i=3 then Polynomial.C (x i)+Polynomial.X else Polynomial.C (x i))

theorem profile_val (x : Point) (r : ℝ) (p : P4) : (profile x p).eval r = eval (shift x r) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [profile]
  | add p q hp hq => simp [hp,hq]
  | mul_X p i hp => rw [map_mul,Polynomial.eval_mul,hp,map_mul]; congr 1; by_cases hi : i=3 <;> simp [profile,hi,shift]

theorem profile_der (x : Point) (r : ℝ) (p : P4) : (profile x p).derivative.eval r = eval (shift x r) (pderiv 3 p) := by
  have eq : (profile x p).derivative=profile x (pderiv 3 p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simp [profile,pderiv_C]
    | add p q hp hq => simp [hp,hq]
    | mul_X p i hp =>
      rw [map_mul,Polynomial.derivative_mul,hp,pderiv_mul,map_add,map_mul,map_mul]
      congr 2; by_cases hi : i=3 <;> simp [profile,hi,Ne.symm,Pi.single_apply]
  rw [eq,profile_val]

private theorem shift_cont {S : Type*} [TopologicalSpace S] (z : S → Point) (cz : Continuous z) :
    Continuous fun a : S×ℝ => shift (z a.1) a.2 :=
  (cz.comp continuous_fst).update 3 (((continuous_apply 3).comp (cz.comp continuous_fst)).add continuous_snd)

theorem profile_family {S : Type*} [TopologicalSpace S] (z : S → Point) (cz : Continuous z) (p : P4) :
    (∃ D, ∀ s, (profile (z s) p).natDegree ≤ D) ∧ ∀ i, Continuous fun s => (profile (z s) p).coeff i := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [profile,continuous_const]
  | add p q hp hq =>
    obtain ⟨⟨A,ha⟩,ca⟩ := hp; obtain ⟨⟨B,hb⟩,cb⟩ := hq
    simp only [map_add,Polynomial.coeff_add]; exact ⟨⟨max A B,fun s => (Polynomial.natDegree_add_le ..).trans (max_le_max (ha s) (hb s))⟩,fun i => (ca i).add (cb i)⟩
  | mul_X p j hp =>
    obtain ⟨⟨D,hd⟩,hc⟩ := hp
    have cx (i : ℕ) : Continuous (fun s : S => (Polynomial.C (z s j)).coeff i) := by
      by_cases hi : i=0 <;> simp [Polynomial.coeff_C,hi,continuous_const]; exact (continuous_apply j).comp cz
    have c (i : ℕ) : Continuous (fun s => (profile (z s) (X j)).coeff i) := by
      by_cases e : j=3
      · simp only [profile,eval₂Hom_X',if_pos e,Polynomial.coeff_add]; exact (cx _).add continuous_const
      · simpa [profile,e] using cx i
    have h (s : S) : (profile (z s) (X j)).natDegree ≤ 1 := by
      by_cases e : j=3 <;> simp [profile,e,Polynomial.natDegree_add_le_of_degree_le]
    simp only [map_mul,Polynomial.coeff_mul]; refine ⟨⟨D+1,fun s => Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hd _) (h _))⟩,?_⟩
    intro i; exact continuous_finsetSum _ fun j _ => (hc _).mul (c _)

private theorem amplitude {S : Type*} [TopologicalSpace S] [CompactSpace S] (z : S → Point) (cz : Continuous z)
    (p : P4) (b : ℝ) {η : ℝ} (he : 0<η) : ∃ A>0, ∀ a ∈ Ioo 0 A, ∀ c ∈ Ioo 0 A, ∀ s u, u ∈ Icc 0 b →
    |a*eval (shift (z s) u) p+c|<η ∧ |a*eval (shift (z s) u) (pderiv 3 p)|<η := by
  let K := (Set.univ : Set S) ×ˢ Icc 0 b
  have ck : IsCompact K := isCompact_univ.prod isCompact_Icc
  have bound (F : P4) : ∃ C : ℝ, 0≤C ∧ ∀ s u, u ∈ Icc 0 b → |eval (shift (z s) u) F|≤C := by
    have cf : Continuous fun y : S×ℝ => eval (shift (z y.1) y.2) F := F.continuous_eval.comp (shift_cont z cz)
    obtain ⟨C,hC⟩ := ck.bddAbove_image cf.abs.continuousOn
    exact ⟨max 0 C,le_max_left ..,fun s u hu => (hC ⟨(s,u),⟨Set.mem_univ _,hu⟩,rfl⟩).trans (le_max_right ..)⟩
  obtain ⟨C,hC,h₁⟩ := bound p; obtain ⟨D,hD,h₂⟩ := bound (pderiv 3 p)
  refine ⟨η/(C+D+2),by positivity,?_⟩; intro a ha c hc s u hu
  have ca := (lt_div_iff₀ (by positivity : 0<C+D+2)).mp ha.2
  have cc := (lt_div_iff₀ (by positivity : 0<C+D+2)).mp hc.2
  have a₁ := mul_le_mul_of_nonneg_left (h₁ s u hu) ha.1.le
  have a₂ := mul_le_mul_of_nonneg_left (h₂ s u hu) ha.1.le
  constructor
  · apply (abs_add_le ..).trans_lt; rw [abs_mul,abs_of_pos ha.1,abs_of_pos hc.1]
    by_cases ac : a≤c
    · nlinarith [mul_le_mul_of_nonneg_right ac hC,mul_nonneg hc.1.le hD,hc.1]
    · nlinarith [mul_nonneg ha.1.le hD]
  · rw [abs_mul,abs_of_pos ha.1]; nlinarith [mul_nonneg ha.1.le hC]

/-- One wall/one sign. `k` may be different on every compact clip. `ε` can
be chosen AFTER listing all scalar comparisons. No genericity hypothesis on
`p` or its specialized fibers. -/
theorem shared_surface {J : Type*} [Fintype J] (S : J → Type*) [∀ j, TopologicalSpace (S j)]
    [∀ j, CompactSpace (S j)] [∀ j, T2Space (S j)] [∀ j, Nonempty (S j)]
    (z : ∀ j, S j → Point) (cz : ∀ j, Continuous (z j)) (p q : P4) {d L : ℕ}
    (hd : 0<d) (dq : q.totalDegree≤d) (nq : coeff (Finsupp.single 1 d) q ≠ 0) (dp : p.totalDegree≤L)
    (k : J → ℕ) (pos : ∀ j, 0<k j) (low : ∀ j s i, i<k j → (profile (z j s) p).coeff i=0)
    (lead : ∀ j s, 0<(profile (z j s) p).coeff (k j)) {ε : ℝ} (he : 0<ε) (left right : ℝ) (levels : Finset (ℝ×ℝ)) :
    ∃ (F : P4) (δ : ℝ), 0<δ ∧ (∀ j, Nonempty (Sheet (fun s => profile (z j s) (F+C δ)) δ ε)) ∧
      (∃ E : Finset Point, E.card ≤ 4*d*(2*L+10)^3 ∧ ∀ x, x ∈ E ↔ eval x q=0 ∧ issues F left right x) ∧
      (∀ x : Point, (x 0,x 1) ∈ levels → ¬issues F left right x) ∧
      (∀ x, eval x q=0 → eval x F=0 → ¬(eval x (pderiv 3 F)=0 ∧ eval x (pderiv 3 (pderiv 3 F))=0 ∧
        eval x (pderiv 3 (pderiv 3 (pderiv 3 F)))=0)) ∧
      (∃ a c : ℝ, 0<a ∧ F=force (p+C c) (2*L) a) := by
  choose D hD using fun j => (profile_family (z j) (cz j) p).1
  have cont j := (profile_family (z j) (cz j) p).2
  choose b hb Δ hΔ valid using fun j => lift_level (fun s => profile (z j s) p) (pos j) (hD j) (cont j) (low j) (lead j) he
  obtain ⟨δ,hδ,lim⟩ := PacketBlock.common_small Δ hΔ
  choose lo hlo η hη lift using fun j => valid j δ ⟨hδ,lim j⟩
  let h := 2*L
  let P : P4 := X 0^(h+10)+X 2^(h+8)+X 3^(h+9)+X 2^(h+6)*X 3+X 0^(h+3)*X 3^2
  choose A hA amp using fun j => amplitude (z j) (cz j) P (b j) (hη j)
  obtain ⟨a,ha,hA'⟩ := PacketBlock.common_small A hA
  have cap := cap_of_total (w := w) (fun i => by fin_cases i <;> decide) dp
  have dp' := cap.add ((capC w (-δ)).mono (Nat.zero_le _))
  obtain ⟨B,hB⟩ := forbidden_offsets _ dp' ha.ne' levels left right
  obtain ⟨c,hc,nc,avoid⟩ := avoid_quartic hd q dq nq _ dp' ha.ne' ha B
  let F := force (p+C (-δ)) h a + C c
  have eq : F+C δ=p+C a*P+C c := by simp [F,force,P]; ring
  have ident : F=force (p+C (c-δ)) h a := by simp [F,force]; ring
  refine ⟨F,δ,hδ,?_,?_,hB c nc,avoid,a,c-δ,ha,ident⟩
  · intro j; apply lift j _ (by simp_rw [profile_val]; exact (F+C δ).continuous_eval.comp (shift_cont _ (cz j)))
    · intro s u hu; rw [profile_val,profile_val,eq,map_add,map_add,map_mul,eval_C,eval_C];
      convert (amp j a ⟨ha,hA' j⟩ c ⟨hc.1,hc.2.trans (hA' j)⟩ s u hu).1 using 2; ring
    · intro s u hu; rw [profile_der,profile_der,eq]; simp only [map_add,pderiv_C,pderiv_C_mul,map_mul,eval_C,map_zero,add_zero,add_sub_cancel_left]
      exact (amp j a ⟨ha,hA' j⟩ c ⟨hc.1,hc.2.trans (hA' j)⟩ s u ⟨(hlo j).1.le.trans hu.1,hu.2⟩).2
  · rw [ident]; exact issue_pool hd q dq nq _ (cap.add ((capC w _).mono (Nat.zero_le _))) ha.ne' left right

end
end Research104.FiberSweep.Polar
