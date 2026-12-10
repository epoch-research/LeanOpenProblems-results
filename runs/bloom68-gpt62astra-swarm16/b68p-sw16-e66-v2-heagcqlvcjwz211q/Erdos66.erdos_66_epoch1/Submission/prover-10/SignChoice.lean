import FormalConjecturesUtil

/-! # Antidiagonals with small signed sums

A fourth moment bound supplies a uniform power-saving in each ordinary convolution coefficient.
-/

namespace Erdos66.SignFamily
open Finset
variable {I : Type*} [Fintype I] [DecidableEq I]

private def sg (b : Bool) : ℤ := if b then -1 else 1

private theorem sg_toggle (b : Bool) : sg (!b) = -sg b := by cases b <;> decide
private theorem sg_sq (b : Bool) : sg b ^ 2 = 1 := by cases b <;> decide

private abbrev signAt (ω : I → Bool) (i : I) : ℤ := sg (ω i)
private def T (E : Finset (I × I)) (ω : I → Bool) : ℤ :=
  ∑ e ∈ E, signAt ω e.1 * signAt ω e.2

private def flip (i : I) (ω : I → Bool) : I → Bool := Function.update ω i (!(ω i))

omit [Fintype I] in
private theorem flip_flip (i : I) (ω : I → Bool) : flip i (flip i ω) = ω := by
  ext j
  by_cases hj : j = i <;> simp [hj, flip]

private theorem sum_flip (i : I) (f : (I → Bool) → ℤ) : ∑ ω, f (flip i ω) = ∑ ω, f ω := by
  apply Finset.sum_nbij' (flip i) (flip i) <;> simp [flip_flip]

private theorem sum_odd_flip (i : I) (f : (I → Bool) → ℤ) (h : ∀ ω, f (flip i ω) = -f ω) :
    ∑ ω, f ω = 0 := by
  have h1 := sum_flip i f
  simp_rw [h] at h1
  rw [Finset.sum_neg_distrib] at h1
  omega

/-- We only need the first endpoints to be private. -/
private def Private (E : Finset (I × I)) : Prop :=
  ∀ e ∈ E, e.1 ≠ e.2 ∧ ∀ f ∈ E, f ≠ e → e.1 ≠ f.1 ∧ e.1 ≠ f.2

omit [Fintype I] [DecidableEq I] in
private theorem sub_private {E F : Finset (I × I)} (h : Private F) (hs : E ⊆ F) :
    Private E := by
  intro e he; exact ⟨(h e (hs he)).1, fun f hf hne => (h e (hs he)).2 f (hs hf) hne⟩

private theorem moments (E : Finset (I × I)) (hE : Private E) :
    let N := (Fintype.card (I → Bool) : ℤ)
    ((∑ ω, T E ω ^ 2) = N * #E) ∧
      ((∑ ω, T E ω ^ 4) = N * (3*(#E:ℤ)^2-2*#E)) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [T]
  | insert e E he ih =>
    set N := (Fintype.card (I→Bool) : ℤ)
    obtain ⟨ih2, ih4⟩ := ih (sub_private hE (Finset.subset_insert e E))
    change ∑ ω, T E ω ^ 2 = N * #E at ih2
    change ∑ ω, T E ω ^ 4 = N * (3*(#E:ℤ)^2-2*#E) at ih4
    let X := fun ω : I → Bool ↦ signAt ω e.1 * signAt ω e.2
    have hsum (ω) : T (insert e E) ω = X ω + T E ω := Finset.sum_insert he
    have hrad (ω) : X ω ^ 2 = 1 := by simp [X, mul_pow, sg_sq]
    have hrad4 (ω) : X ω ^ 4 = 1 := by rw [show (4:ℕ) = 2 * 2 by decide, pow_mul, hrad, one_pow]
    have hfirst := hE _ (Finset.mem_insert_self _ _)
    have hte (ω) : T E (flip e.1 ω) = T E ω := by
      apply Finset.sum_congr rfl
      intro f hf
      have hfe : f ≠ e := by rintro rfl; exact he hf
      obtain ⟨hf1,hf2⟩ := hfirst.2 _ (Finset.mem_insert_of_mem hf) hfe
      simp [signAt, flip, hf1.symm, hf2.symm]
    have hxe (ω) : X (flip e.1 ω) = - X ω := by
      simp [X, signAt, flip, hfirst.1.symm, sg_toggle]
    have hodd (j : ℕ) : ∑ ω, X ω * (T E ω)^j = 0 := by
      refine sum_odd_flip e.1 _ fun ω ↦ ?_
      rw [hxe, hte, neg_mul]
    have hsq (ω) : T (insert e E) ω ^ 2 = T E ω ^ 2 + 2*(X ω * T E ω ^ 1) + 1 := by
      rw [hsum]; linear_combination hrad ω
    have hqu (ω) : T (insert e E) ω ^ 4 = T E ω ^ 4 + 4*(X ω*T E ω^3) +
        6*T E ω^2 + 4*(X ω*T E ω^1) + 1 := by
      rw [hsum]; linear_combination hrad4 ω + (6*T E ω^2+4*X ω*T E ω)*(hrad ω)
    change (∑ ω, T (insert e E) ω ^ 2) = N * _ ∧ (∑ ω, T (insert e E) ω^4) = N * _
    simp_rw [hsq, hqu, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hodd, hodd, ih2, ih4]
    constructor <;> simp [he, N] <;> ring

/-- The ordinary antidiagonal of the finite label interval. -/
def anti (K s : ℕ) : Finset (Fin K × Fin K) := univ.filter fun ij ↦ ij.1.val+ij.2.val=s

private def half (K s : ℕ) := (anti K s).filter fun ij ↦ ij.1 < ij.2

private theorem half_private (K s : ℕ) : Private (half K s) := by
  intro e he
  simp [half, anti] at he
  refine ⟨ne_of_lt he.2, ?_⟩
  intro f hf hne
  simp [half, anti] at hf
  obtain ⟨a,b⟩ := e; obtain ⟨c,d⟩ := f
  dsimp only at he hf ⊢
  refine ⟨?_, ?_⟩
  · rintro rfl; apply hne; exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  · rintro rfl; omega

private theorem half_card_le (K s : ℕ) : #(half K s) ≤ K := by
  have h : #(half K s) ≤ #(univ : Finset (Fin K)) := by
    apply card_le_card_of_injOn Prod.fst (fun _ _ ↦ mem_univ _)
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd h
    change a = c at h; subst c
    simp [half, anti] at hab hcd
    exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  simpa using h

private theorem total_moment (K : ℕ) :
    ∑ ω, ∑ s ∈ range (2*K), T (half K s) ω ^ 4 ≤ ∑ _ : Fin K → Bool, 6*(K:ℤ)^3 := by
  let N := (Fintype.card (Fin K → Bool) : ℤ)
  have h (s : ℕ) : ∑ ω, T (half K s) ω ^ 4 ≤ N*(3*(K:ℤ)^2) := by
    rw [(moments _ (half_private K s)).2]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hle : (#(half K s) : ℤ) ≤ K := by exact_mod_cast half_card_le K s
    nlinarith [sq_le_sq₀ (by positivity) (show (0:ℤ) ≤ K by positivity) |>.2 hle,
      show (0:ℤ) ≤ #(half K s) by positivity]
  rw [sum_comm]
  calc _ ≤ ∑ _s ∈ range (2*K), N*(3*(K:ℤ)^2) := sum_le_sum fun s _ ↦ h s
       _ = _ := by simp [N]; ring

private theorem split_anti {K s : ℕ} (ω : Fin K → Bool) :
    |T (anti K s) ω| ≤ 2*|T (half K s) ω| + 1 := by
  let U := anti K s
  let f := fun ij : Fin K × Fin K ↦ signAt ω ij.1 * signAt ω ij.2
  let D := U.filter fun ij ↦ ij.1 = ij.2
  let L := U.filter fun ij ↦ ¬ij.1 < ij.2
  let G := L.filter fun ij ↦ ¬ij.1 = ij.2
  have hLD : (L.filter fun ij ↦ ij.1 = ij.2) = D := by
    ext ⟨a,b⟩; simp [L,D]; grind
  have hb : ∑ ij ∈ G, f ij = T (half K s) ω := by
    refine sum_nbij' Prod.swap Prod.swap ?_ ?_ (by simp) (by simp) ?_
    · rintro ⟨a,b⟩ h
      simp [G,L,U,anti,half, Nat.add_comm] at *
      omega
    · rintro ⟨a,b⟩ h
      simp [G,L,U,anti,half, Nat.add_comm] at *
      omega
    · intro ij hij; exact mul_comm _ _
  have hdle : #D ≤ 1 := by
    apply card_le_one.mpr
    rintro ⟨a,b⟩ ab ⟨c,d⟩ cd
    simp [D, U, anti] at ab cd
    ext <;> dsimp <;> omega
  have hde : ∑ ij ∈ D, f ij = (#D:ℤ) := by
    calc _ = ∑ _ij ∈ D, (1:ℤ) := by
                apply sum_congr rfl
                intro ij hij
                have he := (mem_filter.mp hij).2
                dsimp [f]; rw [he, ← sq]; exact sg_sq _
         _ = _ := by simp
  have h1 := sum_filter_add_sum_filter_not U (fun ij ↦ ij.1 < ij.2) f
  have h2 := sum_filter_add_sum_filter_not L (fun ij ↦ ij.1 = ij.2) f
  rw [hLD] at h2
  change (∑ ij ∈ D,f ij) + (∑ ij ∈ G, f ij) = ∑ ij ∈ L, f ij at h2
  rw [hb, hde] at h2
  change T (half K s) ω + (∑ ij ∈ L, f ij) = T (anti K s) ω at h1
  rw [← h1, ← h2, show T (half K s) ω + (↑(#D) + T (half K s) ω) =
    (2* T (half K s) ω)+↑(#D) by ring]
  calc _ ≤ |(2:ℤ)*T (half K s) ω| + |(#D:ℤ)| := abs_add_le ..
       _ ≤ _ := by rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ 2),
                     abs_of_nonneg (by positivity : 0 ≤ (#D:ℤ))]; omega

/-- There are signs whose signed sum is `O(K^(3/4))` on *every* address antidiagonal.
The fourth-power version avoids a constant hidden in an asymptotic statement. -/
theorem exists_signs (K : ℕ) (hK : 0 < K) :
    ∃ e : Fin K → ℤ, (∀ i, e i = 1 ∨ e i = -1) ∧
      ∀ s : ℕ, (∑ ij ∈ anti K s, e ij.1 * e ij.2)^4 ≤ 500 * (K:ℤ)^3 := by
  classical
  obtain ⟨ω,_,hω⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty (total_moment K)
  refine ⟨fun i ↦ sg (ω i), fun i ↦ by cases h : ω i <;> simp [sg], ?_⟩
  intro s
  have hK1 : (1:ℤ) ≤ K := by exact_mod_cast hK
  by_cases hs : s < 2*K
  · have hsingle : T (half K s) ω ^ 4 ≤ 6 * (K:ℤ)^3 := by
      exact (single_le_sum (f := fun s ↦ T (half K s) ω ^ 4) (fun _ _ ↦ by positivity)
        (Finset.mem_range.mpr hs)).trans hω
    change T (anti K s) ω ^ 4 ≤ _
    have hsplit := split_anti (K := K) (s := s) ω
    rw [← (show Even 4 from ⟨2,rfl⟩).pow_abs (T (anti K s) ω)]
    rw [← (show Even 4 from ⟨2,rfl⟩).pow_abs (T (half K s) ω)] at hsingle
    by_cases hzero : T (half K s) ω = 0
    · rw [hzero, abs_zero, mul_zero, zero_add] at hsplit
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hsplit 4
      norm_num at hpow
      nlinarith [one_le_pow₀ hK1 (n:=3)]
    · have h1 : 1 ≤ |T (half K s) ω| := by have := abs_pos.mpr hzero; omega
      have hle : |T (anti K s) ω| ≤ 3*|T (half K s) ω| := by omega
      have hpow := pow_le_pow_left₀ (abs_nonneg _) hle 4
      rw [mul_pow] at hpow
      nlinarith [show 0 ≤ (K:ℤ)^3 by positivity]
  · have h : anti K s = ∅ := by
      ext ⟨a,b⟩; simp [anti]; omega
    simp [h]

end Erdos66.SignFamily

namespace Erdos66.SignFamily
open Finset

/-- A step allowing the labels to be chosen pairwise coprime and `3 mod 4`. -/
def stride (K : ℕ) : ℕ := 4 * (K+1).factorial

/-- Coefficients for `K` parabolic charts, plus an optional extra at `t = K`. -/
def label (K t : ℕ) : ℕ := stride K * (t+1) - 1

theorem stride_pos (K : ℕ) : 0 < stride K := by unfold stride; positivity

theorem label_succ (K t : ℕ) : label K t + 1 = stride K * (t+1) :=
  Nat.sub_add_cancel (Nat.mul_pos (stride_pos K) (by omega))

theorem label_mod_four (K t : ℕ) : label K t % 4 = 3 := by
  have h := label_succ K t
  rw [stride, mul_assoc] at h
  omega

theorem label_pos (K t : ℕ) : 0 < label K t := by have := label_mod_four K t; omega

theorem label_strictMono (K : ℕ) : StrictMono (label K) := by
  intro a b hab
  have ha := label_succ K a
  have hb := label_succ K b
  have hlt : stride K * (a+1) < stride K * (b+1) := Nat.mul_lt_mul_of_pos_left (by omega) (stride_pos K)
  omega

theorem label_coprime_stride (K t : ℕ) : (label K t).Coprime (stride K) := by
  apply Nat.coprime_of_dvd
  intro q hq hqt hqa
  have hq1 : q ∣ 1 := by
    have h := hqa.trans (dvd_mul_right (stride K) (t+1))
    rw [← label_succ] at h
    exact (Nat.dvd_add_right hqt).mp h
  exact hq.not_dvd_one hq1

private theorem coprime_label_lt {K i j : ℕ} (hij : i < j) (hj : j ≤ K) :
    (label K i).Coprime (label K j) := by
  apply Nat.coprime_of_dvd
  intro q hq hqi hqj
  have hdiv : q ∣ stride K * (j-i) := by
    have hi := label_succ K i
    have hj := label_succ K j
    have heq : label K j - label K i = stride K * (j-i) := by
      rw [show j - i = (j+1) - (i+1) by omega, Nat.mul_sub, ← hi, ← hj]
      omega
    rw [← heq]
    exact Nat.dvd_sub hqj hqi
  have hnot : ¬ q ∣ stride K :=
    hq.coprime_iff_not_dvd.mp (Nat.Coprime.of_dvd_left hqi (label_coprime_stride K i))
  refine hnot ?_
  have hqd := (hq.dvd_mul.mp hdiv).resolve_left hnot
  exact hqd.trans ((Nat.dvd_factorial (by omega : 0 < j-i) (by omega : j-i ≤ K+1)).trans
    (dvd_mul_left _ _))

theorem coprime_label {K i j : ℕ} (hi : i ≤ K) (hj : j ≤ K) (hne : i ≠ j) :
    (label K i).Coprime (label K j) := by
  rcases lt_or_gt_of_ne hne with h|h
  · exact coprime_label_lt h hj
  · exact (coprime_label_lt h hi).symm

private theorem coprime_eight_label (K t : ℕ) : (8:ℕ).Coprime (label K t) := by
  have h2 : Nat.Coprime 2 (label K t) :=
    Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (by have := label_mod_four K t; omega)
  exact (h2.pow_left 3)

private theorem cneg_coprime {u : ℕ} (hu : 0 < u) : (u-1).Coprime u := by
  apply Nat.coprime_of_dvd
  intro q hq h1 h2
  apply hq.not_dvd_one
  have heq : u = (u-1)+1 := by omega
  exact (Nat.dvd_add_right h1).mp (heq ▸ h2)

/-- A reduced residue class on which all the Legendre symbols of the labels have
specified signs. This choice also makes `p = 1 mod 8`. -/
theorem signs_progression {K : ℕ} (e : Fin (K+1) → ℤ) (he : ∀ i, e i = 1 ∨ e i = -1) :
    ∃ m a : ℕ, 0 < m ∧ a.Coprime m ∧
      ∀ p : ℕ, [Fact (Nat.Prime p)] → p ≡ a [MOD m] →
        (p ≡ 1 [MOD 8] ∧ ∀ i, quadraticChar (ZMod p) (label K (i : Fin (K+1)) : ℕ) = e i) := by
  classical
  let u := fun i : Fin (K+1) ↦ label K i
  let r := fun i ↦ if e i = 1 then 1 else u i-1
  let B := ∏ i, u i
  have hpair : Set.Pairwise (↑(univ : Finset (Fin (K+1))) : Set _) (fun i j ↦ Nat.Coprime (u i) (u j)) := by
    intro i _ j _ h
    exact coprime_label (by omega) (by omega) (fun hv ↦ h (Fin.ext hv))
  let b := Nat.chineseRemainderOfFinset r u univ (fun i _ ↦ (label_pos _ _).ne') hpair
  have cop8 : (8:ℕ).Coprime B := by
    apply Nat.Coprime.prod_right
    intro i _; exact coprime_eight_label _ _
  let a := Nat.chineseRemainder cop8 1 b
  have ha8 : (a : ℕ) ≡ 1 [MOD 8] := a.prop.1
  have hab (i : Fin (K+1)) : (a : ℕ) ≡ r i [MOD u i] :=
    (a.prop.2.of_dvd (dvd_prod_of_mem u (mem_univ i))).trans (b.prop i (mem_univ i))
  refine ⟨8*B,a,?_,?_,?_⟩
  · have hB : 0 < B := prod_pos fun i _ ↦ label_pos _ _
    positivity
  · apply Nat.Coprime.mul_right
    · exact (show Nat.gcd (a:ℕ) 8 = 1 by rw [ha8.gcd_eq]; simp)
    · apply Nat.Coprime.prod_right
      intro i _
      change Nat.gcd (a:ℕ) (u i) = 1
      rw [(hab i).gcd_eq]; dsimp only [r]
      split_ifs
      · simp
      · exact cneg_coprime (label_pos _ _)
  · intro p inst hp
    have hp8 := (hp.of_dvd (dvd_mul_right 8 B)).trans ha8
    have hp4 : p % 4 = 1 := by have hlt : p%8=1 := hp8; omega
    refine ⟨hp8,?_⟩
    intro i
    have hpi := (hp.of_dvd ((dvd_prod_of_mem u (mem_univ i)).trans (dvd_mul_left B 8))).trans (hab i)
    have hui := label_mod_four K (↑i)
    have hu1 : 1 < u i := by dsimp only [u]; omega
    have huodd : Odd (u i) := Nat.odd_iff.mpr (by dsimp only [u]; omega)
    have hjac : jacobiSym (p:ℤ) (u i) = e i := by
      rcases he i with h|h
      · simp only [r, h, if_true] at hpi
        rw [show e i = 1 from h, ← jacobiSym.one_left (u i)]
        apply jacobiSym.mod_left'
        exact_mod_cast hpi
      · simp only [r, h, Int.reduceNeg, neg_eq_self, one_ne_zero, if_false] at hpi
        rw [show e i = -1 from h, ← ZMod.χ₄_nat_three_mod_four hui, ← jacobiSym.at_neg_one huodd]
        apply jacobiSym.mod_left'
        have hr : (p : ℤ) % (u i) = ((u i-1 : ℕ):ℤ) % (u i) := by exact_mod_cast hpi
        rw [hr, Nat.cast_sub (Nat.one_le_of_lt hu1), Nat.cast_one]
        rw [show ((u i:ℕ):ℤ) - 1 = -1 + ↑(u i) by ring, Int.add_emod_right]
    have hs := jacobiSym.quadratic_reciprocity_one_mod_four hp4 huodd
    have hleg : legendreSym p (↑(u i)) = e i := by
      rw [jacobiSym.legendreSym.to_jacobiSym, ← hs, hjac]
    simpa only [legendreSym, Int.cast_natCast, u] using hleg

/-- All inputs for the digit constructor. A single arithmetic progression of primes
realizes the desired signs and a private nonsquare (`label K K`), simultaneously. -/
theorem choose_labels (K : ℕ) (hK : 0 < K) :
    ∃ m a : ℕ, 0 < m ∧ a.Coprime m ∧ ∀ p : ℕ, [Fact (Nat.Prime p)] → p ≡ a [MOD m] →
      p ≡ 1 [MOD 8] ∧ quadraticChar (ZMod p) (label K K : ℕ) = -1 ∧
      (∀ s : ℕ, (∑ ij ∈ anti K s,
        quadraticChar (ZMod p) (label K ij.1.val : ℕ) *
        quadraticChar (ZMod p) (label K ij.2.val : ℕ))^4 ≤ 500*(K:ℤ)^3) := by
  obtain ⟨e, hsign, hsum⟩ := exists_signs K hK
  let e' := Fin.snoc (α := fun _ : Fin (K+1) ↦ ℤ) e (-1 : ℤ)
  have he' (i : Fin (K+1)) : e' i = 1 ∨ e' i = -1 := by
    cases i using Fin.lastCases <;> simp [e', Fin.snoc_castSucc, hsign]
  obtain ⟨m,a,hm,ha,hp⟩ := signs_progression e' he'
  refine ⟨m,a,hm,ha,?_⟩
  intro p inst hpa
  obtain ⟨h8,hφ⟩ := hp p hpa
  refine ⟨h8, ?_, ?_⟩
  · simpa [e'] using hφ (Fin.last K)
  · intro s
    have eqn (i : Fin K) : quadraticChar (ZMod p) (label K i.val : ℕ) = e i := by
      simpa [e'] using hφ i.castSucc
    simp_rw [eqn]
    exact hsum _

end Erdos66.SignFamily
