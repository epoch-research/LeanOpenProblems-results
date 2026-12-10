import Submission.SplitTable
import Submission.OrchardLock

/-! # Separation of class weights at a split
Outside a list of bounded size, marks with strongly separated geometric line
weight and column weight have negligible quadratic total.
-/
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false
namespace Erdos104.SplitTable
open AffineCutting CutEnergy Finset
universe u v w z
variable {I J K E : Type*} [DecidableEq I] [DecidableEq J] [DecidableEq K]

/-- `n²` budget for the product of two roles at a column-position, even if
both have unbounded identifier multiplicities. -/
theorem column_budget (C : Finset K) (x : K → ℂ) (B : Finset J) (l : J → ℙ) (P : Finset ℙ) :
    (∑ q ∈ P, wt C x q.1 * (hits B l q).card) ≤ C.card * B.card := by
  let f (u : K × J) : ℙ := (x u.1, x u.1 * (l u.2).1 + (l u.2).2)
  have hone (q : ℙ) : wt C x q.1 * (hits B l q).card ≤ (grp (C ×ˢ B) f q).card := by
    rw [show wt C x q.1 = (grp C x q.1).card from rfl, ← card_product]
    apply card_le_card
    intro u hu
    obtain ⟨hc, hb⟩ := mem_product.mp hu
    obtain ⟨huC,hx⟩ := mem_filter.mp hc
    obtain ⟨huB,hq⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_product.mpr ⟨huC,huB⟩,Prod.ext hx (by simpa [f,hx] using hq)⟩
  refine (sum_le_sum (fun q _ ↦ hone q)).trans ?_
  simpa only [grp,sum_card_fiberwise_eq_card_filter, ← card_product] using
    (card_filter_le (C ×ˢ B) (fun u ↦ f u ∈ P))

abbrev H (A : Finset I) (l : I → ℙ) (T : ℕ) (p : ℙ) := (hits (light A l T) l p).card

private theorem line_cap (P : Finset ℙ) {a b : ℙ} (hab : a ≠ b) :
    (P.filter (fun q ↦ OnLine q a ∧ OnLine q b)).card ≤ 1 :=
  card_le_one_iff.mpr (fun {u v} hu hv ↦ graph_unique hab (mem_filter.mp hu).2.1
    (mem_filter.mp hu).2.2 (mem_filter.mp hv).2.1 (mem_filter.mp hv).2.2)

/-- Common cutoff for all lists of labels, in integer arithmetic. -/
theorem intermediate_cut (L : ℕ) (hL : 1 < L) : ∃ R : ℕ, ∀ (I : Type u) [DecidableEq I] (A : Finset I) (l : I → ℙ)
    (P : Finset ℙ) (T n : ℕ), A.card ≤ n → (∀ p ∈ P, R*T ≤ H A l T p) →
    (∀ p ∈ P, L * H A l T p ≤ n) → L*∑ p ∈ P, (H A l T p)^2 ≤ 12*n^2 := by
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have hLp : (0:ℝ) < L := by positivity
  obtain ⟨R,hR⟩ := complex_line_cuts.energy (ε := 1/(L:ℝ)) (by positivity) ((div_lt_one hLp).mpr hL')
  refine ⟨R,fun I _ A l P T n hAn hlo hhi ↦ ?_⟩
  have he (p : ℙ) : (∑ a ∈ lines A l T with OnLine p a, (wt A l a:ℝ)) = H A l T p := by
    exact_mod_cast (trunc_load A l T p).symm
  have h := hR (lines A l T) P (fun g ↦ (wt A l g:ℝ)) (T:ℝ) (n/L) 1
    (by positivity) (by positivity) (fun i hi ↦ ⟨by positivity, by exact_mod_cast (mem_filter.mp hi).2⟩)
    (fun _ _ _ _ ↦ line_cap P) (fun p hp ↦ by simp only [he]; exact_mod_cast hlo p hp)
    (fun p hp ↦ by simp only [he]; rw [le_div_iff₀ hLp,mul_comm]; exact_mod_cast hhi p hp)
  simp only [he, Nat.cast_one, mul_one] at h
  have hsum := (wt_budget A l T).trans hAn
  have hsum' : ∑ g ∈ lines A l T, (wt A l g:ℝ) ≤ n := by exact_mod_cast hsum
  have hsmall : (∑ p ∈ P, (H A l T p : ℝ)^2) ≤ 12*(n:ℝ)^2/L := by
    calc
      _ ≤ _ := h
      _ ≤ 4*(n/L : ℝ)*n + 8*(1/(L:ℝ))*n^2 := by gcongr
      _ = _ := by ring
  rw [le_div_iff₀ hLp,mul_comm] at hsmall
  exact_mod_cast hsmall

/-- Removing the diagonal line weights bounds the total at all rich positions,
including arbitrarily many positions on one single heavy graph. -/
theorem card_macro (A : Finset I) (l : I → ℙ) (P : Finset ℙ) {T n L : ℕ} (hn : 0<n)
    (hAn : A.card ≤ n) (hRL : (2*L)*T ≤ n) (hm : ∀ p ∈ P, n ≤ L * H A l T p) :
    P.card ≤ 2*L^2 := by
  let S := lines A l T
  let hit (q : ℙ) := S.filter (OnLine q)
  let w (g : ℙ) := (wt A l g:ℝ)
  have he (p : ℙ) : load hit w S p = H A l T p := by
    have hH : (H A l T p:ℝ) = ∑ g ∈ S with OnLine p g, w g := by dsimp only [S,w]; exact_mod_cast trunc_load A l T p
    rw [hH,load,sum_filter]
    apply sum_congr rfl; intro g hg; simp [CutEnergy.val,hit,hg]
  by_cases hL : L=0
  · have : P=∅ := not_nonempty_iff_eq_empty.mp (fun ⟨p,hp⟩ ↦ by simpa [hL, hn.ne'] using hm p hp)
    simp [this]
  have h := pair_budget S P hit w T 1
    (fun g hg ↦ ⟨by dsimp [w]; positivity,by dsimp [w]; exact_mod_cast (mem_filter.mp hg).2⟩)
    (fun a ha b hb hab ↦ by simpa [hit,ha,hb] using line_cap P hab)
    (fun p hp ↦ by
      rw [he]; have hh : L * (2*T) ≤ L * H A l T p := by
        calc
          _ = 2*L*T := by ring
          _ ≤ n := hRL
          _ ≤ _ := hm p hp
      exact_mod_cast Nat.le_of_mul_le_mul_left hh (Nat.pos_of_ne_zero hL))
  simp only [he,Nat.cast_one,mul_one] at h
  have hs : ∑ g ∈ S, w g ≤ n := by dsimp only [S,w]; exact_mod_cast (wt_budget A l T).trans hAn
  have hnat : ∑ p ∈ P, (H A l T p)^2 ≤ 2*n^2 := by
    exact_mod_cast (h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sum_nonneg fun i _ ↦ Nat.cast_nonneg (wt A l i)) hs 2) (by norm_num)))
  apply Nat.le_of_mul_le_mul_right (b := 2*L^2) (a := P.card) (c := n^2) _ (by positivity)
  calc
    _ = ∑ _p ∈ P, n^2 := by simp
    _ ≤ ∑ p ∈ P, (L*H A l T p)^2 := sum_le_sum fun p hp ↦ Nat.pow_le_pow_left (hm p hp) _
    _ = L^2 * ∑ p ∈ P, (H A l T p)^2 := by simp only [mul_pow,← mul_sum]
    _ ≤ L^2 * (2*n^2) := Nat.mul_le_mul_left _ hnat
    _ = _ := by ring

private theorem Table.cap_at (F : Table I J K E) {d T : ℕ} {S : Finset E} (hd : F.Caps d)
    (hs : S ⊆ F.M) (hl : ∀ e∈S, wt F.A F.la (F.la (F.a e)) ≤ T) (p : ℙ) :
    let m := (grp S F.p p).card
    m ≤ d * H F.A F.la T p * (hits F.B F.lb p).card ∧
    m ≤ d * H F.A F.la T p * wt F.C F.x p.1 := by
  let G := grp S F.p p
  have hG : G ⊆ F.M := (filter_subset ..).trans hs
  have hA : ∀ e ∈ G, F.a e ∈ hits (light F.A F.la T) F.la p := by
    intro e he
    obtain ⟨hS,hep⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨F.memA e (hs hS),hl e hS⟩,hep ▸ F.onA e (hs hS)⟩
  constructor
  · apply (hd.ab.mono hG).card_le _ _ hA
    intro e he; obtain ⟨hS,hep⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨F.memB e (hs hS),hep ▸ F.onB e (hs hS)⟩
  · apply (hd.ac.mono hG).card_le _ (grp F.C F.x p.1) hA
    intro e he; obtain ⟨hS,hep⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨F.memC e (hs hS),(F.onC e (hs hS)).symm.trans (congrArg Prod.fst hep)⟩

/-- Funding a locked subfamily. No unused geometric triples are counted. -/
private theorem Table.locked (F : Table I J K E) {d n Q L R T : ℕ} (hd : F.Caps d) (hn : F.Size n)
    {S : Finset E} (hs : S ⊆ F.M) (hA : ∀ e∈S, wt F.A F.la (F.la (F.a e)) ≤ T)
    (hC : ∀ e∈S, (Q*R)*T ≤ wt F.C F.x (F.x (F.c e)))
    (hsmall : ∀ e∈S, L * H F.A F.la T (F.p e) ≤ n) (hQ : 0<Q)
    (hcut : ∀ P : Finset ℙ, (∀ p ∈ P, R*T ≤ H F.A F.la T p) →
      (∀ p ∈ P, L * H F.A F.la T p ≤ n) → L*∑ p ∈ P, (H F.A F.la T p)^2 ≤ 12*n^2) :
    Q*L*S.card ≤ d*(L+12*Q^2)*n^2 := by
  let P := S.image F.p
  let a (p : ℙ) := H F.A F.la T p
  let b (p : ℙ) := (hits F.B F.lb p).card
  let c (p : ℙ) := wt F.C F.x p.1
  let m (p : ℙ) := (grp S F.p p).card
  let high (p : ℙ) : Prop := c p ≤ Q*a p
  have hm : S.card = ∑ p ∈ P, m p := card_eq_sum_card_fiberwise (fun e he ↦ mem_image_of_mem _ he)
  have h1 (p : ℙ) : Q * m p ≤ d * (c p * b p) + (if high p then (d*Q^2)*a p^2 else 0) := by
    have ⟨hi,hj⟩ := F.cap_at hd hs hA p
    split_ifs with hp
    · calc
        _ ≤ Q * (d*a p*c p) := Nat.mul_le_mul_left _ hj
        _ ≤ Q * (d*a p*(Q * a p)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hp)
        _ ≤ _ := by nlinarith only [Nat.zero_le (d*(c p*b p))]
    · have hp' := Nat.le_of_lt (Nat.lt_of_not_ge hp)
      calc
        _ ≤ Q * (d*a p*b p) := Nat.mul_le_mul_left _ hi
        _ = d * (Q*a p) * b p := by ring
        _ ≤ d * c p * b p := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp')
        _ = _ := by ring
  have hmid := hcut (P.filter high) (fun p hp ↦ by
    obtain ⟨hpP,hq⟩ := mem_filter.mp hp
    obtain ⟨e,he,rfl⟩ := mem_image.mp hpP
    have hc := hC e he
    rw [← F.onC e (hs he),mul_assoc] at hc
    exact Nat.le_of_mul_le_mul_left (hc.trans hq) hQ)
    (fun p hp ↦ by obtain ⟨e,he,rfl⟩ := mem_image.mp (mem_filter.mp hp).1; exact hsmall e he)
  have hb := (column_budget F.C F.x F.B F.lb P).trans (Nat.mul_le_mul hn.2.2 hn.2.1)
  have hh := sum_le_sum (s := P) (fun p _ ↦ h1 p)
  simp only [← mul_sum,sum_add_distrib] at hh
  rw [← sum_filter (s := P) high (fun p ↦ d*Q^2 * a p^2), ← mul_sum] at hh
  rw [← hm] at hh
  change Q*S.card ≤ d * _ + d*Q^2 * _ at hh
  change _ ≤ d*(L+12*Q^2)*n^2
  have h2 : L*(Q*S.card) ≤ L*(d*(n*n))+ (d*Q^2)*(12*n^2) := by
    calc
      _ ≤ L*(d*(∑ p ∈ P, c p*b p) + d*Q^2*(∑ p ∈ P with high p, a p^2)) := Nat.mul_le_mul_left _ hh
      _ = L*(d*(∑ p ∈ P, c p*b p)) + d*Q^2*(L*∑ p ∈ P with high p, a p^2) := by ring
      _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hb)) (Nat.mul_le_mul_left _ hmid)
  calc
    _ = L*(Q*S.card) := by ring
    _ ≤ _ := h2
    _ = _ := by ring

/-- For any requested accuracy `1/h`, outside at most `J₀` exceptional positions,
all marks having the column weight at least `R` times the A-graph weight have
total at most `n²/h`. The exceptions form one list independent of the tested marks.
No hypothesis here about fixed triples or bounded tags. -/
theorem heavy_column (d h : ℕ) : ∃ R J₀ : ℕ, 0<R ∧
    ∀ (I : Type u) (J : Type v) (K : Type w) (E : Type z) [DecidableEq I] [DecidableEq J] [DecidableEq K]
    (F : Table I J K E) (n : ℕ), 0<n → F.Caps d → F.Size n →
    ∃ bad : Finset ℙ, bad.card ≤ J₀ ∧ ∀ (S : Finset E), S ⊆ F.M →
      (∀ e∈S, F.p e ∉ bad) → (∀ e∈S, R * wt F.A F.la (F.la (F.a e)) ≤ wt F.C F.x (F.x (F.c e))) →
      h * S.card ≤ n^2 := by
  let Z := 2*d*h^2 + 1
  let Q := 2*(d+1)*Z
  let L := 12*Q^2+2
  have hZ : 0<Z := Nat.succ_pos _
  have hQ : 0<Q := by dsimp [Q]; positivity
  have hL : 1<L := by dsimp [L]; omega
  obtain ⟨k,hk⟩ := intermediate_cut.{u} L hL
  let R := Q*k+2*L
  have hR : 0<R := by dsimp [R]; omega
  refine ⟨R,2*L^2,hR,fun I J K E _ _ _ F n hnp hd hn ↦ ?_⟩
  let Tₘ := n/R
  let P := F.M.image F.p
  let bad := P.filter fun p ↦ n < L * H F.A F.la Tₘ p
  have hr : (2*L)*Tₘ ≤ n := (Nat.mul_le_mul_right _ (show 2*L ≤ R by dsimp [R]; omega)).trans
    (Nat.mul_div_le n R)
  refine ⟨bad,card_macro _ _ bad hnp hn.1 hr (fun p hp ↦ (mem_filter.mp hp).2.le), fun S hs hout hsep ↦ ?_⟩
  by_cases hS : S.Nonempty
  · obtain ⟨s,hse⟩ := hS
    let f i := R * wt F.A F.la (F.la i)
    let g c := wt F.C F.x (F.x c)
    obtain ⟨i₀, hi₀, hlock⟩ := OrchardLock.interval_marks S F.A F.C ⟨_,F.memA s (hs hse)⟩ F.a F.c f g
      (fun e he ↦ F.memA e (hs he)) (fun e he ↦ F.memC e (hs he)) hsep d
      (fun i _ j _ ↦ hd.ac.mono hs i j)
    let S' := S.filter fun e ↦ f (F.a e) ≤ f i₀ ∧ f i₀ ≤ g (F.c e)
    let T := wt F.A F.la (F.la i₀)
    have hS'M : S' ⊆ F.M := (filter_subset ..).trans hs
    have hAL (e : E) (he : e∈S') : wt F.A F.la (F.la (F.a e)) ≤ T :=
      Nat.le_of_mul_le_mul_left (mem_filter.mp he).2.1 hR
    have hCL (e : E) (he : e∈S') : R*T ≤ wt F.C F.x (F.x (F.c e)) := (mem_filter.mp he).2.2
    have hcut (e : E) (he : e∈S') : L * H F.A F.la T (F.p e) ≤ n := by
      have hTr : T ≤ Tₘ := (Nat.le_div_iff_mul_le hR).mpr (by
        rw [mul_comm]
        exact (hCL e he).trans ((wt_le ..).trans hn.2.2))
      have hmono : hits (light F.A F.la T) F.la (F.p e) ⊆ hits (light F.A F.la Tₘ) F.la (F.p e) :=
        filter_subset_filter _ (fun i hi ↦ mem_filter.mpr ⟨(mem_filter.mp hi).1,(mem_filter.mp hi).2.trans hTr⟩)
      have hx := hout e (mem_filter.mp he).1
      have hmn : L*H F.A F.la Tₘ (F.p e) ≤ n := Nat.le_of_not_gt fun hz ↦ hx (mem_filter.mpr
        ⟨mem_image_of_mem _ (hS'M he),hz⟩)
      exact (Nat.mul_le_mul_left _ (card_le_card hmono)).trans hmn
    have hlocked := F.locked hd hn hS'M hAL (Q := Q) (L := L) (R := k)
      (fun e he ↦ (Nat.mul_le_mul_right T (show Q*k ≤ R by dsimp [R]; omega)).trans (hCL e he))
      hcut hQ (fun B ↦ hk I F.A F.la B T n hn.1)
    have hcoef : Z*(d*(L+12*Q^2)) ≤ Q*L := by
      calc
        _ ≤ Z*(d*(L+L)) := by gcongr; dsimp [L]; omega
        _ = (2*d*Z)*L := by ring
        _ ≤ Q*L := by dsimp [Q]; gcongr; omega
    have hS' : Z*S'.card ≤ n^2 := by
      apply Nat.le_of_mul_le_mul_left (c := Q*L) _ (by positivity)
      calc
        _ = Z*(Q*L*S'.card) := by ring
        _ ≤ Z*(d*(L+12*Q^2)*n^2) := Nat.mul_le_mul_left _ hlocked
        _ = (Z*(d*(L+12*Q^2)))*n^2 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ hcoef
    have hh : (h*S.card)^2 ≤ (n^2)^2 := by
      calc
        _ = h^2*S.card^2 := mul_pow ..
        _ ≤ h^2*(2*d*F.A.card*F.C.card*S'.card) := Nat.mul_le_mul_left _ hlock
        _ = (2*d*h^2*S'.card)*(F.A.card*F.C.card) := by ring
        _ ≤ (Z*S'.card)*(n*n) := Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ _))
            (Nat.mul_le_mul hn.1 hn.2.2)
        _ ≤ (n^2)*(n*n) := Nat.mul_le_mul_right _ hS'
        _ = _ := by ring
    exact (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp hh
  · simp [not_nonempty_iff_eq_empty.mp hS]

end Erdos104.SplitTable
