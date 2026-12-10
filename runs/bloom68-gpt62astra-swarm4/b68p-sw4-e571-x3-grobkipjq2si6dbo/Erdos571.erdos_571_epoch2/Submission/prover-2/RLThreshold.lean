import Submission.RLCapBridge

/-! # Increasing richness budgets and simultaneous short-section cleaning
At each new length the supply threshold is chosen after the previous cap has
been fixed. Thus there is no circular choice of the richness and density constants. -/

namespace Erdos571.PathCount
open Finset SimpleGraph
open scoped Classical
variable {V : Type*} {G : SimpleGraph V} {I : Type*} {k : ℕ}

/-- Exact interface needed from the rich branch: an upper count of sections at
the new blocker, after bounding the multiplicity of the old clean suffix. -/
def RichBudget (H : SimpleGraph I) (side : I → Bool) (k : ℕ) : Prop :=
  ∀ (j K T P : ℕ) (hj : 2 ≤ j), j ≤ k → 0 < K →
  ∃ B ≥ P, ∃ d₀ : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}, d₀ ≤ d → (∀ v, G.degree v ≤ K*d) →
    ¬Nonempty (RLRoute H side k G) →
    T * #{p : Trace G j | Rich G B j (first p) (last p) ∧
      Clean P (seg p 1 (j-1) (by omega))} ≤ Fintype.card V * d^j

/-- Test exactly the consecutive sections of length at most `j`. Noninjective
traces are discarded once at the start. -/
def ShortClean (B j : ℕ) {k : ℕ} (p : Trace G k) : Prop :=
  Function.Injective p.atPos ∧ ∀ a l : ℕ, ∀ h : a+l ≤ k, 2 ≤ l → l ≤ j →
    ¬Rich G B l (p ⟨a,by omega⟩) (p ⟨a+l,by omega⟩)

lemma ShortClean.section {k j B : ℕ} {p : Trace G k} (hp : ShortClean B j p)
    (a l : ℕ) (h : a+l ≤ k) (hl : l ≤ j) : Clean B (seg p a l h) := by
  refine ⟨?_,?_⟩
  · intro u v he; have := congrArg Fin.val (hp.1 he); simp at this; exact Fin.ext this
  · intro i q hi hq
    simpa only [seg_apply,Nat.add_assoc] using hp.2 (a+i) q (by omega) hq (by omega)

private lemma rich_down {B P j : ℕ} (hle : P ≤ B) {x y : V} (h : Rich G B j x y) : Rich G P j x y :=
  fun s hs => h s (hs.trans hle)

private lemma added_sections {m j P B : ℕ} (hB : P ≤ B) (hj : 2 ≤ j+1) (_hjm : j+1 ≤ m)
    (p : Trace G m) (hp : ShortClean P j p) (hbad : ¬ ShortClean B (j+1) p) :
    ∃ a : Fin (m+1), ∃ h : a.val+(j+1) ≤ m,
      Rich G B (j+1) (first (seg p a.val (j+1) h)) (last (seg p a.val (j+1) h)) ∧
      Clean P (seg (seg p a.val (j+1) h) 1 j (by omega)) := by
  have he : ¬ ∀ (a l : ℕ) (h : a+l ≤ m), 2 ≤ l → l ≤ j+1 →
      ¬Rich G B l (p ⟨a,by omega⟩) (p ⟨a+l,by omega⟩) := fun h => hbad ⟨hp.1,h⟩
  push Not at he
  obtain ⟨a,l,h,h2,hj',hr⟩ := he
  have hlen : l=j+1 := by
    by_contra hh; exact (hp.2 _ _ h h2 (by omega)) (rich_down hB hr)
  subst l
  refine ⟨⟨a,by omega⟩,h,?_,?_⟩
  · simpa only [first_seg,last_seg] using hr
  · have he' : seg (seg p a (j+1) h) 1 j (by omega) = seg p (a+1) j (by omega) := by
      ext i; simp only [seg_apply,Nat.add_assoc]
    rw [he']; exact hp.section _ _ _ le_rfl

/-- Each new failure comes from one position of a short trace with a clean suffix. -/
private lemma failure_step [Fintype V] [DecidableRel G.Adj] {D P B m j : ℕ} (hD : ∀ v, G.degree v ≤ D)
    (hle : P ≤ B) (hj : 2 ≤ j+1) (hjm : j+1 ≤ m) :
    #{p : Trace G m | ¬ ShortClean B (j+1) p} ≤ #{p : Trace G m | ¬ ShortClean P j p} +
    (m+1) * (#{p : Trace G (j+1) | Rich G B (j+1) (first p) (last p) ∧ Clean P (seg p 1 j (by omega))} * D^(m-(j+1))) := by
  classical
  let F := univ.filter (fun p : Trace G (j+1) => Rich G B (j+1) (first p) (last p) ∧ Clean P (seg p 1 j (by omega)))
  let Q (a : Fin (m+1)) := if h : a.val+(j+1) ≤ m then univ.filter (fun p : Trace G m => seg p a.val (j+1) h ∈ F) else ∅
  have hcov : (univ.filter (fun p : Trace G m => ¬ ShortClean B (j+1) p)) ⊆
      (univ.filter (fun p : Trace G m => ¬ ShortClean P j p)) ∪ univ.biUnion Q := by
    intro p hp
    by_cases h : ShortClean P j p
    · obtain ⟨a,ha,h₁,h₂⟩ := added_sections hle hj hjm p h (mem_filter.mp hp).2
      apply mem_union_right; apply mem_biUnion.mpr; refine ⟨a,mem_univ _,?_⟩
      simp only [Q,dif_pos ha,mem_filter,mem_univ,true_and,F]; exact ⟨h₁,h₂⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hq (a : Fin (m+1)) : #(Q a) ≤ #F * D^(m-(j+1)) := by
    by_cases h : a.val+(j+1) ≤ m
    · simpa only [Q,dif_pos h] using subtrace_lift_le hD h F
    · simp [Q,h]
  have h := (card_le_card hcov).trans (card_union_le ..)
  apply h.trans; apply Nat.add_le_add_left
  exact card_biUnion_le.trans (by simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s:=univ) (fun a _ => hq a))

/-- A single final blocker suffices for all short lengths. The crude bound per
level is deliberately expressed with `K^m`, independent of that level. -/
private theorem all_short_aux [Fintype I] (H : SimpleGraph I) (side : I → Bool) (k K T : ℕ)
    (hK : 0 < K) (hbudget : RichBudget H side k) (j : ℕ) (hj : j ≤ k) :
    ∃ B d₀ : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {d : ℕ}, d₀ ≤ d → (∀ v, G.degree v ≤ K*d) → ¬Nonempty (RLRoute H side k G) →
      T * #{p : Trace G (k+2) | ¬ ShortClean B j p} ≤
        T*(k+3)^2*Fintype.card V*(K*d)^(k+1) + j*(k+3)*K^(k+2)*Fintype.card V*d^(k+2) := by
  classical
  have hinit (j : ℕ) (hj' : j ≤ 1) : ∃ B d₀ : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}, d₀ ≤ d → (∀ v, G.degree v ≤ K*d) →
      ¬Nonempty (RLRoute H side k G) → T * #{p : Trace G (k+2) | ¬ ShortClean B j p} ≤
        T*(k+3)^2*Fintype.card V*(K*d)^(k+1) + j*(k+3)*K^(k+2)*Fintype.card V*d^(k+2) := by
    refine ⟨0,0,?_⟩;intro V _ _ G _ d hd hD _
    have he (p : Trace G (k+2)) : ShortClean 0 j p ↔ Function.Injective p.atPos :=
      ⟨And.left,fun hh => ⟨hh,fun a l h hl hjl => by omega⟩⟩
    simp only [he]; have hh := Nat.mul_le_mul_left T (noninj_card_le hD (k+2))
    exact (show T * #{p : Trace G (k+2) | ¬Function.Injective p.atPos} ≤
        T*(k+3)^2*Fintype.card V*(K*d)^(k+1) from by simpa only [mul_assoc,show k+2-1=k+1 by omega] using hh).trans (Nat.le_add_right ..)
  induction j with
  | zero => exact hinit _ (by omega)
  | succ i ih =>
    rcases eq_or_lt_of_le (Nat.zero_le i) with h|h
    · subst i; exact hinit _ (by omega)
    obtain ⟨P,N,hP⟩ := ih (by omega)
    obtain ⟨B,hle,B₀,hB⟩ := hbudget (i+1) K T P (by omega) hj hK
    refine ⟨B,max N B₀,?_⟩; intro V _ _ G _ d hd hD hno
    let m := k+2
    let n := Fintype.card V
    let F := univ.filter (fun p : Trace G (i+1) => Rich G B (i+1) (first p) (last p) ∧ Clean P (seg p 1 i (by omega)))
    have hsmall : T*F.card ≤ n*d^(i+1) := hB G ((le_max_right ..).trans hd) hD hno
    have hprev := hP G ((le_max_left ..).trans hd) hD hno
    have hcut := failure_step (m:=m) hD hle (j:=i) (by omega) (by dsimp [m];omega)
    have hterm : T*(F.card*(K*d)^(m-(i+1))) ≤ n*d^m*K^m := by
      have hcomb : i+1+(m-(i+1))=m := by dsimp [m]; omega
      calc _ = (T*F.card)*d^(m-(i+1))*K^(m-(i+1)) := by rw [mul_pow];ring
           _ ≤ (n*d^(i+1))*d^(m-(i+1))*K^m := Nat.mul_le_mul (Nat.mul_le_mul_right _ hsmall)
              (Nat.pow_le_pow_right hK (by omega))
           _ = _ := by rw [mul_assoc n, ←pow_add,hcomb]
    replace hcut := Nat.mul_le_mul_left T hcut
    change T * #{p : Trace G m | ¬ ShortClean B (i+1) p} ≤
      T*(#{p : Trace G m | ¬ ShortClean P i p} + (m+1)*(F.card*(K*d)^(m-(i+1)))) at hcut
    rw [mul_add,←mul_assoc, mul_comm T (m+1),mul_assoc] at hcut
    apply hcut.trans ((Nat.add_le_add hprev (Nat.mul_le_mul_left _ hterm)).trans _)
    dsimp only [n,m]; ring_nf;exact le_rfl

/-- Positive mass of injective traces all of whose sections through length `k`
are clean, unless the route is already present. -/
theorem many_shortClean [Fintype I] (H : SimpleGraph I) (side : I → Bool) (k K : ℕ)
    (hK : 0 < K) (hb : RichBudget H side k) :
    ∃ B d₀ : ℕ, ∀ {V : Type} [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ}, d₀ ≤ d → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) → ¬Nonempty (RLRoute H side k G) →
      Fintype.card V*d^(k+2) ≤ 2*#{p : Trace G (k+2) | ShortClean B k p} := by
  classical
  let T := 4*(k+1)*(k+3)*K^(k+2)
  have hT : 0<T := by dsimp [T];positivity
  obtain ⟨B,N,hN⟩ := all_short_aux H side k K T hK hb k le_rfl
  refine ⟨B,max N (4*(k+3)^2*K^(k+1)),?_⟩
  intro V _ _ G _ d hd hmin hmax hno
  let n := Fintype.card V
  have hcut : 4*(k+3)^2*K^(k+1) ≤ d := (le_max_right ..).trans hd
  have h := hN G ((le_max_left ..).trans hd) hmax hno
  have h₁ : 4*((k+3)^2*n*(K*d)^(k+1)) ≤ n*d^(k+2) := by
    calc _ = n*d^(k+1)*(4*(k+3)^2*K^(k+1)) := by rw [mul_pow]; ring
         _ ≤ n*d^(k+1)*d := Nat.mul_le_mul_left _ hcut
         _ = _ := by rw [mul_assoc,←pow_succ]
  have h₂ : 4*(k*(k+3)*K^(k+2)*n*d^(k+2)) ≤ T*(n*d^(k+2)) := by
    dsimp only [T]; nlinarith only [Nat.mul_le_mul_right ((k+3)*K^(k+2)*n*d^(k+2)) (Nat.le_succ k)]
  have hbad : 2 * #{p : Trace G (k+2) | ¬ ShortClean B k p} ≤ n*d^(k+2) := by
    apply Nat.le_of_mul_le_mul_left (c:=2*T) _ (by omega)
    change T*#{p : Trace G (k+2) | ¬ ShortClean B k p} ≤ T*(k+3)^2*n*(K*d)^(k+1)+k*(k+3)*K^(k+2)*n*d^(k+2) at h
    nlinarith only [h,Nat.mul_le_mul_left T h₁,h₂]
  have hpart := card_filter_add_card_filter_not (s:=univ) (fun p : Trace G (k+2) => ShortClean B k p)
  have hfull := card_trace_ge hmin (k+2)
  simp only [card_univ] at hpart
  rw [←hpart] at hfull
  change n*d^(k+2) ≤ _ at hfull
  change n*d^(k+2) ≤ _; omega

/-- The natural-degree finite dichotomy, with all constants outside the host
quantifier, in the precise form used by the real-scale transfer. -/
theorem route_of_budget_mass [Fintype I] (H : SimpleGraph I) (side : I → Bool)
    (hH : H.Preconnected) (hs : ∀ u v, H.Adj u v → side u ≠ side v) (k : ℕ) (hk : 0 < k)
    (hb : RichBudget H side k) (K : ℕ) (hK : 1 ≤ K) :
    ∃ A d₀ : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ},
        0 < Fintype.card V → d₀ ≤ d → (∀ v, d ≤ G.degree v) → (∀ v, G.degree v ≤ K*d) →
        (∀ m ≤ 2 * K * d, Fintype.card V ^ 2 * A * extremalNumber m H < Fintype.card V * d ^ (k+2)) →
        Nonempty (RLRoute H side k G) := by
  classical
  obtain ⟨B,d₀,hB⟩ := many_shortClean H side k K hK hb
  let A := (k+3)^(k+3) * pathCap B k * ((pathCap B k)^2)^(k-1)
  refine ⟨2*A,d₀,?_⟩
  intro V _ G _ d hn hd hd' hD hm
  letI : Nonempty V := Fintype.card_pos_iff.mp hn
  by_contra hno
  have hlarge := hB G hd hd' hD hno
  let s := univ.filter (fun p : Trace G (k+2) => ShortClean B k p)
  apply hno (route_of_clean_trace_mass hk side hH (fun {_ _} h => hs _ _ h) s
    (fun _ hp => (mem_filter.mp hp).2.1) (fun _ hp _ _ h hl => ((mem_filter.mp hp).2).section _ _ h hl) hD ?_)
  intro m hmw
  have hm' := (hm m (by simpa only [mul_assoc] using hmw)).trans_le hlarge
  apply Nat.lt_of_mul_lt_mul_left (a:=2)
  calc 2*_ = Fintype.card V^2 * (2*A) * extremalNumber m H := by dsimp [A]; ring
       _ < 2 * #s := hm'

end Erdos571.PathCount
