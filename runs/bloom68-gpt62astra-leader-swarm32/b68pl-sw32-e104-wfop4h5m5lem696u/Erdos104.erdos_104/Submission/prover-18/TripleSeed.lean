import Submission.SeedBootstrap

/-! # Three-pair sampling with unrestricted compatibility masks
Each vertex has a dense family of admissible triples of rows of its link
matching.  The mask need not contain a product subset.  We propagate a
lower bound on its mean score and keep a separate majorant for second moments.
-/
namespace Erdos104.Seed.Triple
open Finset
open scoped BigOperators
open Erdos104.Seed
noncomputable section

abbrev Trip (X : Type*) := X × X × X
abbrev Slot (Ω : Type*) := Trip (Ω × Ω)

variable {α Ω V : Type*} {L : ℕ}

/-- The same matching is independent in the three row positions, but only
some joint row choices are admissible. -/
def layer (h : Links α L) (G : α → Finset (Trip (Fin L))) (R : Rule α) : Rule α where
  valid S p := ∃ t∈G p,
    (R.valid S (h.left p t.1) ∧ R.valid S (h.right p t.1)) ∧
    (R.valid S (h.left p t.2.1) ∧ R.valid S (h.right p t.2.1)) ∧
    (R.valid S (h.left p t.2.2) ∧ R.valid S (h.right p t.2.2))
  mono hh ht := by
    obtain ⟨t,hg,⟨a,b⟩,⟨c,d⟩,e,f⟩ := ht
    exact ⟨t,hg,⟨R.mono hh a,R.mono hh b⟩,⟨R.mono hh c,R.mono hh d⟩,R.mono hh e,R.mono hh f⟩

structure Mask (α Ω : Type*) [Fintype Ω] (R : Rule α) (a b m D : ℝ) where
  full : Gate α Ω a b
  score : α → Ω → ℝ
  pos : ∀ p w, 0 ≤ score p w
  bounded : ∀ p w, score p w ≤ full.score p w
  mean : ∀ p, m ≤ 𝔼 w, score p w
  pool : Ω → Finset α
  size : (𝔼 w, ((pool w).card:ℝ)) ≤ D
  valid : ∀ p w, score p w ≠ 0 → R.valid (pool w) p

private lemma sep [Fintype Ω] [Fintype V] (f : Ω → ℝ) (g : V → ℝ) :
    (𝔼 t : Ω×V, f t.1*g t.2)=(𝔼 x, f x)*(𝔼 y, g y) := by
  rw [Fintype.expect_mul_expect]; simpa only [univ_product_univ] using (expect_product (univ : Finset Ω) univ _)

private lemma sep3 [Fintype Ω] (f g h : Ω → ℝ) :
    (𝔼 t : Trip Ω, f t.1*(g t.2.1*h t.2.2))=(𝔼 x, f x)*((𝔼 y, g y)*(𝔼 z, h z)) :=
  (sep f (fun q : Ω×Ω => g q.1*h q.2)).trans (by rw [sep])

private def leafMask [DecidableEq α] [Fintype α] (k : ℕ) [NeZero k] :
    Mask α (α → Fin k) leaf 1 k 1 ((Fintype.card α:ℝ)/k) :=
  let F := leafFactory (α:=α) k
  ⟨F.gate,F.gate.score,F.gate.pos,fun _ _ => le_rfl, fun p => (F.gate.mean p).ge,F.pool,F.size,F.valid⟩

private def fromrow (h : Links α L) (s : α → Ω → ℝ) (p : α) (i : Fin L) (w : Ω×Ω) :=
  s (h.left p i) w.1 * s (h.right p i) w.2
private def observation (h : Links α L) (s : α → Ω → ℝ) (p : α) (i : Trip (Fin L)) (w : Slot Ω) :=
  fromrow h s p i.1 w.1 * (fromrow h s p i.2.1 w.2.1 * fromrow h s p i.2.2 w.2.2)
private def trimmed (h : Links α L) (G : α → Finset (Trip (Fin L))) (s : α → Ω → ℝ) (p : α) (w : Slot Ω) :=
  (∑ i∈G p, observation h s p i w)/(L:ℝ)^3

private lemma row_nonneg {s : α → Ω → ℝ} (h : Links α L) (hs : ∀p w,0  ≤  s p w) (p i w) : 0 ≤ fromrow h s p i w :=
  mul_nonneg (hs ..) (hs ..)
private lemma obs_nonneg {s : α → Ω → ℝ} (h : Links α L) (hs : ∀p w,0  ≤  s p w) (p i w) : 0 ≤ observation h s p i w :=
  mul_nonneg (row_nonneg h hs ..) (mul_nonneg (row_nonneg h hs ..) (row_nonneg h hs ..))
private lemma obs_mono {s u : α → Ω → ℝ} (h : Links α L) (hs : ∀p w, 0 ≤ s p w) (hT : ∀p w, s p w ≤ u p w) (p i w) :
    observation h s p i w  ≤  observation h u p i w := by
  have hu (p w) := (hs p w).trans (hT p w)
  have row (i w) : fromrow h s p i w ≤ fromrow h u p i w :=
    mul_le_mul (hT ..) (hT ..) (hs ..) (hu ..)
  apply mul_le_mul (row ..) (mul_le_mul (row ..) (row ..) (row_nonneg h hs ..) (row_nonneg h hu ..))
    (mul_nonneg (row_nonneg h hs ..) (row_nonneg h hs ..)) (row_nonneg h hu ..)

private def bigGate [Fintype Ω] [NeZero L] {a b : ℝ} (h : Links α L) (ha : 0 ≤ a) (hb : 0 ≤ b) (F : Gate α Ω a b) :
    Gate α (Slot Ω) (ca L a b*(ca L a b*ca L a b)) (cb L a b*(cb L a b*cb L a b)) :=
  let Z := linkGate h ha hb F
  both Z (both Z Z)

private lemma trimmed_le [Fintype Ω] [NeZero L] {a b : ℝ} (h : Links α L) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (G : α→Finset (Trip (Fin L))) (F : Gate α Ω a b) (s : α→Ω→ℝ) (hs : ∀ p w,0 ≤ s p w) (hT : ∀p w,s p w ≤ F.score p w)
    (p w) : trimmed h G s p w  ≤  (bigGate h ha hb F).score p w := by
  change _  ≤  (𝔼 i, fromrow h F.score p i w.1)*((𝔼 i, fromrow h F.score p i w.2.1)*(𝔼 i, fromrow h F.score p i w.2.2))
  rw [←sep3, Fintype.expect_eq_sum_div_card]
  simp only [Trip, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  rw [show (L:ℝ)*(L*L)=(L:ℝ)^3 by ring]
  unfold trimmed; apply div_le_div_of_nonneg_right _ (by positivity)
  exact (sum_le_sum fun i _ => obs_mono h hs hT p i w).trans
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => obs_nonneg h F.pos p i w))

private lemma mean_lower [Fintype Ω] [NeZero L] {a b m D η : ℝ} {R : Rule α} (M : Mask α Ω R a b m D)
    (h : Links α L) (G : α→Finset (Trip (Fin L))) (hm : 0 ≤ m) (hsize : ∀p, η*(L:ℝ)^3  ≤  (G p).card) (p) :
    η*m^6  ≤  𝔼 w, trimmed h G M.score p w := by
  have hl : 0<(L:ℝ)^3 := by have := Nat.pos_of_ne_zero (NeZero.ne L); positivity
  have h1 (i : Fin L) : m*m ≤ 𝔼 w, fromrow h M.score p i w := by
    unfold fromrow; rw [sep]; exact mul_le_mul (M.mean _) (M.mean _) hm (hm.trans (M.mean _))
  have h2 (i : Trip (Fin L)) : m^6 ≤ 𝔼 w, observation h M.score p i w := by
    unfold observation; rw [sep3, show m^6=(m*m)*((m*m)*(m*m)) by ring]
    gcongr <;> first | positivity | exact h1 _ | exact (mul_nonneg hm hm).trans (h1 _)
  unfold trimmed; simp only [div_eq_mul_inv,← Finset.expect_mul,expect_sum_comm]
  apply (le_div_iff₀ hl).mpr ?_ |> (fun a => by simpa [div_eq_mul_inv] using a)
  calc
    η*m^6*(L:ℝ)^3 = (η*(L:ℝ)^3)*m^6 := by ring
    _  ≤  (G p).card*m^6 := mul_le_mul_of_nonneg_right (hsize p) (by positivity)
    _ = ∑ _i∈G p, m^6 := by simp
    _  ≤  _ := sum_le_sum fun i _ => h2 i

private def joinPool [DecidableEq α] (u : Ω→Finset α) (v : V→Finset α) (w : Ω×V) := u w.1 ∪ v w.2
private lemma join_bound [DecidableEq α] [Fintype Ω] [Fintype V] [Nonempty Ω] [Nonempty V]
    {u : Ω→Finset α} {v : V→Finset α} {D E : ℝ} (h : (𝔼 x, ((u x).card:ℝ)) ≤ D) (h' : (𝔼 x, ((v x).card:ℝ)) ≤ E) :
    (𝔼 w, ((joinPool u v w).card:ℝ)) ≤ D+E := by
  calc
    _ ≤ 𝔼 w : Ω×V, (((u w.1).card:ℝ)+(v w.2).card) := expect_le_expect (fun _ _ => by exact_mod_cast card_union_le ..)
    _ = _ := by rw [show (𝔼 w : Ω×V, (((u w.1).card:ℝ)+(v w.2).card)) =
      𝔼 x, 𝔼 y, (((u x).card:ℝ)+(v y).card) by simpa only [univ_product_univ] using expect_product univ univ _]; simp [expect_add_distrib]
    _ ≤ _ := add_le_add h h'

/-- Masked means multiply, and moments remain bounded by the unrestricted
majorant. One step uses six independent draws. -/
def Mask.step [Fintype Ω] [Nonempty Ω] [DecidableEq α] [NeZero L] {a b m D η : ℝ} {R : Rule α}
    (M : Mask α Ω R a b m D) (h : Links α L) (G : α→Finset (Trip (Fin L)))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m) (hd : ∀p, η*(L:ℝ)^3 ≤ (G p).card) :
    Mask α (Slot Ω) (layer h G R) (ca L a b*(ca L a b*ca L a b)) (cb L a b*(cb L a b*cb L a b))
      (η*m^6) (6*D) where
  full := bigGate h ha hb M.full
  score := trimmed h G M.score
  pos p w := div_nonneg (sum_nonneg (fun _ _ => obs_nonneg h M.pos ..)) (by positivity)
  bounded := trimmed_le h ha hb G M.full M.score M.pos M.bounded
  mean := mean_lower M h G hm hd
  pool := let P := joinPool M.pool M.pool; joinPool P (joinPool P P)
  size := (join_bound (join_bound M.size M.size) (join_bound (join_bound M.size M.size) (join_bound M.size M.size))).trans_eq (by ring)
  valid p w nz := by
    have hs : (∑ i∈G p, observation h M.score p i w) ≠ 0 := fun hh => nz (by simp [trimmed,hh])
    obtain ⟨i,hi,hit⟩ := exists_ne_zero_of_sum_ne_zero hs
    obtain ⟨h1,h23⟩ := mul_ne_zero_iff.mp hit
    obtain ⟨h2,h3⟩ := mul_ne_zero_iff.mp h23
    let P := joinPool M.pool M.pool
    let S := joinPool P (joinPool P P) w
    have one {j : Fin L} {u : Ω×Ω} (hS : P u ⊆ S) (hn : fromrow h M.score p j u ≠ 0) :
        R.valid S (h.left p j) ∧ R.valid S (h.right p j) := by
      obtain ⟨hl,hr⟩ := mul_ne_zero_iff.mp hn
      exact ⟨R.mono (subset_union_left.trans hS) (M.valid _ _ hl),R.mono (subset_union_right.trans hS) (M.valid _ _ hr)⟩
    exact ⟨i,hi,one subset_union_left h1,one (subset_union_left.trans subset_union_right) h2,
      one (subset_union_right.trans subset_union_right) h3⟩

private def diagConst : ℕ := 793^3
private lemma bound_diag {k : ℝ} {L : ℕ} (hk : 1 ≤ k) (hL : k^12 ≤ (L:ℝ)) :
    let a := ca L 1 (k^7)*(ca L 1 (k^7)*ca L 1 (k^7))
    let b := cb L 1 (k^7)*(cb L 1 (k^7)*cb L 1 (k^7))
    cb L a b*(cb L a b*cb L a b) ≤ (diagConst:ℝ) := by
  have hk0 : 0<k := by linarith
  have hl0 := (pow_pos hk0 12).trans_le hL
  have h7 : k^7 ≤ (L:ℝ) := (pow_le_pow_right₀ hk (by decide : 7≤12)).trans hL
  have h1 : ca L 1 (k^7) ≤ 3 := by unfold ca; rw [one_mul,one_mul]; have := (div_le_iff₀ hl0).2 (by linarith only [h7] : 2*k^7 ≤ 2*L); linarith
  have h2 : cb L 1 (k^7) ≤ 2*k^2 := by
    unfold cb; have hh : k^7*k^7/(L:ℝ) ≤ k^2 := (div_le_iff₀ hl0).2
      ((show k^7*k^7=k^2*k^12 by ring).le.trans (mul_le_mul_of_nonneg_left hL (sq_nonneg k)))
    have hkk := one_le_pow₀ (n:=2) hk; linarith
  have h1nn : 0 ≤ ca L 1 (k^7) := by unfold ca; positivity
  have h2nn : 0 ≤ cb L 1 (k^7) := by unfold cb; positivity
  let a := ca L 1 (k^7) * (ca L 1 (k^7)*ca L 1 (k^7))
  let b := cb L 1 (k^7) * (cb L 1 (k^7)*cb L 1 (k^7))
  have ha : a ≤ 27 := by dsimp [a]; nlinarith only [pow_le_pow_left₀ h1nn h1 3]
  have hb : b ≤ 8*k^6 := by dsimp [b]; nlinarith only [pow_le_pow_left₀ h2nn h2 3]
  have hbn : 0 ≤ b := by dsimp [b]; positivity
  have han : 0 ≤ a := by dsimp [a]; positivity
  have h' : b*b/(L:ℝ) ≤ 64 := (div_le_iff₀ hl0).2 <| (mul_self_le_mul_self hbn hb).trans
    ((show (8*k^6)*(8*k^6)=64*k^12 by ring).le.trans (mul_le_mul_of_nonneg_left hL (by norm_num)))
  have hconst : cb L a b ≤ 793 := by unfold cb; nlinarith only [h',mul_self_le_mul_self han ha]
  change cb L a b*(cb L a b*cb L a b) ≤ (diagConst:ℝ)
  rw [show cb L a b*(cb L a b*cb L a b)=(cb L a b)^3 by ring]
  exact (pow_le_pow_left₀ (by unfold cb; positivity) hconst 3).trans_eq (by norm_num [diagConst])

/-- An undamped failure estimate even when masked scores do not have unit mean. -/
private lemma paley [Fintype Ω] [Nonempty Ω] {R : Rule α} {a b m D H : ℝ} (M : Mask α Ω R a b m D)
    (hm : 0 ≤ m) (hH : 0<H) (hb : b ≤ H) (p : α) : (𝔼 w, miss R (M.pool w) p) ≤ 1-m^2/H := by
  classical
  let c := m/H
  have hcn : 0 ≤ c := div_nonneg hm hH.le
  have hb' : (𝔼 w, M.score p w*M.score p w) ≤ H :=
    (expect_le_expect (fun w _ => mul_self_le_mul_self (M.pos p w) (M.bounded p w))).trans ((M.full.diag p).trans hb)
  have hi (w) : miss R (M.pool w) p ≤ 1-(2*c)*M.score p w+c^2*(M.score p w*M.score p w) := by
    by_cases h : R.valid (M.pool w) p
    · simp only [miss,if_pos h]; nlinarith only [sq_nonneg (1-c*M.score p w)]
    · have hh := not_not.mp (mt (M.valid p w) h); simp [miss,h,hh]
  calc
    _ ≤ _ := expect_le_expect (fun w _ => hi w)
    _ = 1-(2*c)*(𝔼 w, M.score p w)+c^2*(𝔼 w, M.score p w*M.score p w) := by
      rw [expect_add_distrib,expect_sub_distrib,←mul_expect,←mul_expect]; simp
    _ ≤ 1-(2*c)*m+c^2*H := by gcongr; exact M.mean p
    _ = _ := by dsimp [c]; field_simp; ring

private lemma layer_bounded [DecidableEq α] {r : ℕ} {R : Rule α} (h : Links α L) (G : α→Finset (Trip (Fin L)))
    (hg : ∀p, (G p).Nonempty) (H : BoundedCert R r) : BoundedCert (layer h G R) (6*r) := by
  intro p
  obtain ⟨i,hi⟩ := hg p
  choose u hu hV using H
  let v : Fin 6 → α := ![h.left p i.1,h.right p i.1,h.left p i.2.1,h.right p i.2.1,h.left p i.2.2,h.right p i.2.2]
  let S := univ.biUnion (fun j => u (v j))
  have good (j : Fin 6) : R.valid S (v j) := R.mono (subset_biUnion_of_mem _ (mem_univ j)) (hV _)
  have hsz : S.card ≤ 6*r := (card_biUnion_le_card_mul _ _ _ (fun j _ => hu (v j))).trans_eq (by simp)
  exact ⟨S,hsz,i,hi,⟨good 0,good 1⟩,⟨good 2,good 3⟩,good 4,good 5⟩

universe u
private structure Packet (α : Type u) (R : Rule α) (D e : ℝ) where
  Ω : Type u
  ft : Fintype Ω
  ne : Nonempty Ω
  samp : @Sampler α Ω ft R D e

private def repeatSamp {α Ω : Type u} [DecidableEq α] [Fintype Ω] [Nonempty Ω] {R : Rule α} {D e : ℝ}
    (S : Sampler α Ω R D e) (he : 0 ≤ e) (n : ℕ) : Packet α R ((n+1 : ℕ)*D) (e^(n+1)) := by
  induction n with
  | zero => simpa using (Packet.mk Ω inferInstance inferInstance S)
  | succ n ih =>
    let : Fintype ih.Ω := ih.ft; let : Nonempty ih.Ω := ih.ne
    have hw := ih.samp.add S (pow_nonneg he _)
    convert Packet.mk _ inferInstance inferInstance hw using 1 <;> push_cast <;> ring

private lemma success_block {n : ℕ} (hn : 0<n) : (1-1/(n:ℝ))^n ≤ 1/2 := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ)<n := by positivity
  have hnn : (0:ℝ) ≤ 1-1/(n:ℝ) := sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one hn').trans_eq (by norm_num))
  have h1 : (1-1/(n:ℝ)) ≤ 1/(1+1/(n:ℝ)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (1/(n:ℝ))]
  have hA := one_add_mul_le_pow (a:=1/(n:ℝ)) (by linarith [show 0 ≤ 1/(n:ℝ) by positivity]) n
  have hz : (n:ℝ)*(1/n)=1 := by field_simp
  rw [hz] at hA
  exact (pow_le_pow_left₀ hnn h1 n).trans ((one_div_pow _ _).le.trans (one_div_le_one_div_of_le (by norm_num) (by linarith only [hA])))

/-- Repeating a sampler with per-root success ≥`1/v` yields one small seed
certifying every leaf. Its overhead is `O(v log n)` and one bounded repair. -/
private theorem amplify {α Ω : Type u} [DecidableEq α] [Fintype α] [Fintype Ω] [Nonempty Ω] {R : Rule α}
    {D : ℝ} {v r : ℕ} (hv : 0<v) (S : Sampler α Ω R D (1-1/v)) (hr : BoundedCert R r) :
    ∃ T : Finset α, (∀p,R.valid T p) ∧ (T.card:ℝ) ≤
      ((v*(Nat.log 2 (Fintype.card α)+1)+1:ℕ):ℝ)*D+r := by
  let N := Fintype.card α
  let t := Nat.log 2 N + 1
  have hv' : (1:ℝ) ≤ v := by exact_mod_cast hv
  let e := 1-1/(v:ℝ)
  have he : 0 ≤ e := sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one hv').trans_eq (by norm_num))
  have he' : e ≤ 1 := by dsimp [e]; linarith [show 0 ≤ 1/(v:ℝ) by positivity]
  let B := repeatSamp S he (v*t)
  let : Fintype B.Ω := B.ft; let : Nonempty B.Ω := B.ne
  obtain ⟨T,hT,hb⟩ := B.samp.complete hr
  have hfail : e^(v*t+1) ≤ 1/(2:ℝ)^t := by
    rw [pow_succ,pow_mul,←one_div_pow]
    exact (mul_le_of_le_one_right (by positivity) he').trans (pow_le_pow_left₀ (pow_nonneg he _) (success_block hv) _)
  have hN : (N:ℝ) ≤ (2:ℝ)^t := by exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1<2) N).le
  have hN' : (N:ℝ) * (1/2^t:ℝ) ≤ 1 := by rw [←div_eq_mul_one_div,div_le_one (by positivity)];exact hN
  have hL := (mul_le_mul_of_nonneg_left hfail (show (0:ℝ)≤N by positivity)).trans hN'
  change (T.card:ℝ) ≤ ((v*t+1:ℕ):ℝ)*D + r*N*e^(v*t+1) at hb
  refine ⟨T,hT,hb.trans (add_le_add_right ?_ _)⟩
  rw [mul_assoc]; exact mul_le_of_le_one_right (by positivity) hL

/-- Any dense `1/J` mask of admissible row triples in each link, not
necessarily containing product sets, admits all-site certificates over
`O_J(n log n / k⁷)` seeds as soon as `L ≥ k¹²`. In particular for `L≈δ n`
the exponent of `n` in the number of seeds is `5/12<1/2`. Depth two is
fixed, and only 36 leaf slots are used for each site. -/
theorem masked_two_layer_seeds {α : Type u} [DecidableEq α] [Fintype α] {k L J : ℕ}
    (hk : 1≤k) (hJ : 0<J) (hl : k^12≤L) (h : Links α L) (G : α→Finset (Trip (Fin L)))
    (hG : ∀p,L^3≤J*(G p).card) :
    ∃ S : Finset α, (∀p,(layer h G (layer h G leaf)).valid S p) ∧ (S.card:ℝ) ≤
      (((793^3*J^14)*(Nat.log 2 (Fintype.card α)+1)+1:ℕ):ℝ)*(36*(Fintype.card α:ℝ)/(k:ℝ)^7)+36 := by
  have hkr : (1:ℝ)≤k := by exact_mod_cast hk
  have hkp : k>0 := hk
  have hJp : (0:ℝ)<J := by exact_mod_cast hJ
  have hLp := (pow_pos hkp 12).trans_le hl
  let : NeZero L := ⟨hLp.ne'⟩
  let : NeZero (k^7) := ⟨(pow_pos hkp _).ne'⟩
  let η := 1/(J:ℝ)
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hmass (p) : η*(L:ℝ)^3 ≤ (G p).card := by
    dsimp only [η]; rw [one_div_mul_eq_div,div_le_iff₀ hJp,mul_comm]; exact_mod_cast hG p
  have hne (p) : (G p).Nonempty := by
    apply card_pos.mp; by_contra! hn
    have hh := hG p; rw [show (G p).card=0 by omega,mul_zero] at hh; have := pow_pos hLp 3; omega
  let P := leafMask (α:=α) (k^7)
  let : Fintype (Slot (α → Fin (k^7))) := inferInstance
  let : Nonempty (Slot (α → Fin (k^7))) := inferInstance
  let Q := P.step h G (η:=η) (by norm_num) (by positivity) (by norm_num) hmass
  let : Fintype (Slot (Slot (α → Fin (k^7)))) := inferInstance
  let : Nonempty (Slot (Slot (α → Fin (k^7)))) := inferInstance
  let W := Q.step h G (η:=η) (by unfold ca; positivity) (by unfold cb; positivity) (by positivity) hmass
  let v := 793^3*J^14
  have hv : 0<v := by dsimp [v]; positivity
  have hf (p : α) := paley (H:=(diagConst:ℝ)) W (by positivity) (by norm_num [diagConst]) (by
    simpa only [Nat.cast_pow] using bound_diag hkr (show (k:ℝ)^12 ≤ L by exact_mod_cast hl)) p
  let R := layer h G (layer h G leaf)
  let T : Sampler α _ R (36*(Fintype.card α:ℝ)/(k:ℝ)^7) (1-1/v) := {
    pool:=W.pool
    size:=W.size.trans_eq (by push_cast; ring)
    fail:=fun p => (hf p).trans_eq (by dsimp only [η,v,diagConst]; push_cast; field_simp) }
  have hc : BoundedCert R 36 := layer_bounded h G hne (layer_bounded h G hne (bounded_leaf (α:=α)))
  exact amplify hv T hc

end
end Erdos104.Seed.Triple
