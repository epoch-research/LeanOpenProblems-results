import FormalConjecturesUtil

/-! # Two-step sampling with sparse matching links
A root chooses two disjoint witness pairs, and each of the four child sites
chooses two further pairs.  Thus there are sixteen leaf slots.  Independent
samples for different slots keep the overlap estimates uniform.
-/

namespace Erdos104.Seed

open Finset
open scoped BigOperators

noncomputable section

variable {α Ω Ψ : Type*}

@[simp] private lemma av_const [Fintype Ω] [Nonempty Ω] (r : ℝ) :
    (𝔼 _ : Ω, r) = r := Fintype.expect_const r

private lemma av_le [Fintype Ω] {f g : Ω → ℝ} (h : ∀ x, f x ≤ g x) :
    (𝔼 x, f x) ≤ 𝔼 x, g x := Finset.expect_le_expect fun x _ => h x

private lemma av_prod [Fintype Ω] [Fintype Ψ] (F : Ω × Ψ → ℝ) :
    (𝔼 q, F q) = 𝔼 x, 𝔼 y, F (x,y) := by
  simpa only [Finset.univ_product_univ] using Finset.expect_product (univ : Finset Ω) univ F

private lemma av_sep [Fintype Ω] [Fintype Ψ] (f : Ω → ℝ) (g : Ψ → ℝ) :
    (𝔼 q : Ω × Ψ, f q.1 * g q.2) = (𝔼 x, f x) * (𝔼 y, g y) := by
  rw [av_prod]; exact (Fintype.expect_mul_expect f g).symm

private lemma av_eval [DecidableEq α] [Fintype α] [Fintype Ω] [Nonempty Ω] (a : α) (f : Ω → ℝ) :
    (𝔼 g : α → Ω, f (g a)) = 𝔼 y, f y := by
  classical
  let e := Equiv.piSplitAt a (fun _ : α => Ω)
  calc
    _ = 𝔼 q : Ω × ({j : α // j ≠ a} → Ω), f q.1 := by
      apply Fintype.expect_equiv e
      intro; rfl
    _ = _ := by rw [av_prod]; simp

private lemma av_eval_pair [DecidableEq α] [Fintype α] [Fintype Ω] [Nonempty Ω] (a b : α) (hab : a ≠ b)
    (f g : Ω → ℝ) :
    (𝔼 h : α → Ω, f (h a) * g (h b)) = (𝔼 x, f x) * (𝔼 y, g y) := by
  classical
  let e := Equiv.piSplitAt a (fun _ : α => Ω)
  let b' : {j : α // j ≠ a} := ⟨b,Ne.symm hab⟩
  have h' : (𝔼 h : α → Ω, f (h a) * g (h b)) =
      𝔼 q : Ω × ({j : α // j ≠ a} → Ω), f q.1 * g (q.2 b') := by
    apply Fintype.expect_equiv e
    intro; rfl
  refine h'.trans ((av_sep f (fun t : {j : α // j ≠ a} → Ω => g (t b'))).trans ?_)
  rw [av_eval]

/-- Matching pair choices around each site. Distinct sites have no common
ordered pair; e.g. the edges of any linear triple system give this property. -/
structure Links (α : Type*) (L : ℕ) where
  left : α → Fin L → α
  right : α → Fin L → α
  il : ∀ p, Function.Injective (left p)
  ir : ∀ p, Function.Injective (right p)
  pair_sep : ∀ {p q i j}, left p i = left q j → right p i = right q j → p = q

/-- Parameters `a,b` bound the off-diagonal and on-diagonal second moments.
    The mean measure of each gate is normalized to one. -/
structure Gate (α Ω : Type*) [Fintype Ω] (a b : ℝ) where
  score : α → Ω → ℝ
  pos : ∀ x w, 0 ≤ score x w
  mean : ∀ x, (𝔼 w, score x w) = 1
  cross : ∀ x y, x ≠ y → (𝔼 w, score x w * score y w) ≤ a
  diag : ∀ x, (𝔼 w, score x w * score x w) ≤ b

private lemma av_spin (K : ℕ) [NeZero K] :
    (𝔼 z : Fin K, if z = 0 then (K : ℝ) else 0) = 1 := by
  rw [Fintype.expect_eq_sum_div_card]
  simp [NeZero.ne K]

def localGate (α : Type*) [DecidableEq α] [Fintype α] (K : ℕ) [NeZero K] :
    Gate α (α → Fin K) 1 K where
  score x ω := if ω x = 0 then K else 0
  pos := by intro _ _;split <;> positivity
  mean x := (av_eval x (fun z : Fin K => if z = 0 then K else 0)).trans (av_spin K)
  cross x y hxy := by
    let f := fun z : Fin K => if z = 0 then (K : ℝ) else 0
    exact le_of_eq <| (av_eval_pair x y hxy f f).trans (by simp [f,av_spin K])
  diag x := by
    let f := fun z : Fin K => if z = 0 then (K : ℝ) else 0
    calc
      _ = 𝔼 w : α → Fin K, K * f (w x) := by
        apply Finset.expect_congr rfl
        intros; dsimp [f]; split <;> simp
      _ = K * (𝔼 w : α → Fin K, f (w x)) := (Finset.mul_expect ..).symm
      _ ≤ _ := by simp only [av_eval x f]; simp [f,av_spin K]

/-- Multiplying independent gates requires simultaneous success. -/
noncomputable def both [Fintype Ω] [Fintype Ψ] {a b c d : ℝ}
    (F : Gate α Ω a b) (G : Gate α Ψ c d) : Gate α (Ω × Ψ) (a*c) (b*d) where
  score p w := F.score p w.1 * G.score p w.2
  pos p w := mul_nonneg (F.pos ..) (G.pos ..)
  mean p := (av_sep _ _).trans (by simp [F.mean,G.mean])
  cross x y hxy := by
    calc
      _ = 𝔼 w : Ω × Ψ, (F.score x w.1 * F.score y w.1) * (G.score x w.2 * G.score y w.2) :=
        Finset.expect_congr rfl fun _ _ => by ring
      _ = _ := av_sep (fun w => F.score x w * F.score y w) (fun w => G.score x w * G.score y w)
      _ ≤ _ := by
        apply mul_le_mul (F.cross _ _ hxy) (G.cross _ _ hxy)
        · exact Finset.expect_nonneg fun _ _ => mul_nonneg (G.pos ..) (G.pos ..)
        · exact le_trans (Finset.expect_nonneg fun _ _ => mul_nonneg (F.pos ..) (F.pos ..))
            (F.cross _ _ hxy)
  diag x := by
    calc
      _ = 𝔼 w : Ω × Ψ, (F.score x w.1 * F.score x w.1) * (G.score x w.2 * G.score x w.2) :=
        Finset.expect_congr rfl fun _ _ => by ring
      _ = _ := av_sep (fun w => F.score x w * F.score x w) (fun w => G.score x w * G.score x w)
      _ ≤ _ := by
        apply mul_le_mul (F.diag x) (G.diag x)
        · exact Finset.expect_nonneg fun _ _ => mul_nonneg (G.pos ..) (G.pos ..)
        · exact le_trans (Finset.expect_nonneg fun _ _ => mul_nonneg (F.pos ..) (F.pos ..)) (F.diag x)

private def tally [Fintype Ω] {a b : ℝ} {L : ℕ} (h : Links α L) (F : Gate α Ω a b)
    (p : α) (w : Ω × Ω) : ℝ := 𝔼 i, F.score (h.left p i) w.1 * F.score (h.right p i) w.2

private def corr [Fintype Ω] {a b : ℝ} (F : Gate α Ω a b) (x y : α) : ℝ :=
    𝔼 w, F.score x w * F.score y w

private lemma corr_nn [Fintype Ω] {a b : ℝ} (F : Gate α Ω a b) (x y : α) :
    0 ≤ corr F x y := Finset.expect_nonneg fun _ _ => mul_nonneg (F.pos ..) (F.pos ..)

private lemma tally_product [Fintype Ω] {a b : ℝ} {L : ℕ} (h : Links α L) (F : Gate α Ω a b)
    (p q : α) :
    (𝔼 w, tally h F p w * tally h F q w) = 𝔼 i, 𝔼 j,
      corr F (h.left p i) (h.left q j) * corr F (h.right p i) (h.right q j) := by
  simp only [tally, Fintype.expect_mul_expect]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl; intro i _
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl; intro j _
  calc
    _ = 𝔼 w : Ω × Ω,
         (F.score (h.left p i) w.1 * F.score (h.left q j) w.1) *
         (F.score (h.right p i) w.2 * F.score (h.right q j) w.2) :=
      Finset.expect_congr rfl (fun _ _ => by ring)
    _ = _ := av_sep (fun w => F.score (h.left p i) w * F.score (h.left q j) w)
                    (fun w => F.score (h.right p i) w * F.score (h.right q j) w)

private lemma av_test_le {L : ℕ} (P : Fin L → Prop) [DecidablePred P] (u : ℝ)
    (hu : 0 ≤ u) (hs : ∀ i j, P i → P j → i = j) :
    (𝔼 i, if P i then u else 0) ≤ u/L := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin]
  apply div_le_div_of_nonneg_right _ (by positivity)
  by_cases h : ∃ i, P i
  · obtain ⟨i,hi⟩ := h
    rw [Finset.sum_eq_single i]
    · simp [hi]
    · intro j _ hne; simp [show ¬ P j from fun h' => hne (hs j i h' hi)]
    · simp
  · simp [not_exists.mp h, hu]

def ca (L : ℕ) (a b : ℝ) := a*a+2*(a*b)/L
def cb (L : ℕ) (a b : ℝ) := a*a+b*b/L

/-- One matching step on two independent copies of a gate. -/
noncomputable def linkGate [Fintype Ω] {L : ℕ} [NeZero L] {a b : ℝ} (h : Links α L)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (F : Gate α Ω a b) :
    Gate α (Ω × Ω) (ca L a b) (cb L a b) where
  score := tally h F
  pos x w := Finset.expect_nonneg fun _ _ => mul_nonneg (F.pos ..) (F.pos ..)
  mean x := by
    unfold tally
    rw [Finset.expect_comm]
    apply (Finset.expect_congr rfl fun i _ => (av_sep (F.score (h.left x i)) (F.score (h.right x i))).trans (by rw [F.mean,F.mean,one_mul])).trans
    exact av_const _
  cross p q hpq := by
    classical
    rw [tally_product]; apply Finset.expect_le univ_nonempty; intro i _
    let P : Fin L → Prop := fun j => h.left p i = h.left q j
    let Q : Fin L → Prop := fun j => h.right p i = h.right q j
    calc
      _ ≤ 𝔼 j : Fin L, (a*a + (if P j then a*b else 0) + (if Q j then a*b else 0)) := by
        apply av_le; intro j
        by_cases hp : P j
        · have hq : ¬ Q j := fun hh => hpq (h.pair_sep hp hh)
          have hc : corr F (h.left p i) (h.left q j) ≤ b := by rw [show _ = _ from hp]; exact F.diag _
          have hd := F.cross _ _ hq
          simp only [if_pos hp,if_neg hq,add_zero]
          have H := mul_le_mul hc hd (corr_nn F (h.right p i) (h.right q j)) hb
          apply H.trans; nlinarith [sq_nonneg a]
        · by_cases hq : Q j
          · have hc := F.cross _ _ hp
            have hd : corr F (h.right p i) (h.right q j) ≤ b := by rw [show _ = _ from hq]; exact F.diag _
            simp only [if_neg hp,if_pos hq,add_zero]
            have H := mul_le_mul hc hd (corr_nn F (h.right p i) (h.right q j)) ha
            apply H.trans; nlinarith [sq_nonneg a]
          · simp only [if_neg hp,if_neg hq,add_zero]
            exact mul_le_mul (F.cross _ _ hp) (F.cross _ _ hq) (corr_nn F _ _) ha
      _ ≤ _ := by
        simp only [Finset.expect_add_distrib,av_const,ca]
        have U := av_test_le P (a*b) (mul_nonneg ha hb)
          (fun _ _ h₁ h₂ => h.il q (h₁.symm.trans h₂))
        have V := av_test_le Q (a*b) (mul_nonneg ha hb)
          (fun _ _ h₁ h₂ => h.ir q (h₁.symm.trans h₂))
        calc
          _ ≤ a*a+(a*b)/L+(a*b)/L := add_le_add (add_le_add le_rfl U) V
          _ = _ := by ring
  diag p := by
    rw [tally_product]; apply Finset.expect_le univ_nonempty; intro i _
    calc
      _ ≤ 𝔼 j : Fin L, (a*a + (if i=j then b*b else 0)) := by
        apply av_le; intro j
        by_cases e : i=j
        · subst j; simp only [ite_true]
          exact le_add_of_nonneg_of_le (mul_self_nonneg a)
            (mul_le_mul (F.diag _) (F.diag _) (corr_nn F _ _) hb)
        · simp only [if_neg e, add_zero]
          exact mul_le_mul (F.cross _ _ (fun h' => e (h.il p h'))) (F.cross _ _ (fun h' => e (h.ir p h')))
            (corr_nn F _ _) ha
      _ ≤ _ := by
        simp only [cb,Finset.expect_add_distrib,av_const]
        exact add_le_add_right (av_test_le (fun j : Fin L => i = j) (b*b) (mul_self_nonneg b) (fun _ _ h₁ h₂ => h₁.symm.trans h₂)) _

/-- A monotone rule for certifying a root from leaf labels. -/
structure Rule (α : Type*) where
  valid : Finset α → α → Prop
  mono : ∀ {S T : Finset α} {x}, S ⊆ T → valid S x → valid T x

/-- The unexpanded certificate is a single leaf. -/
def leaf : Rule α := ⟨fun S p => p ∈ S, fun h h' => h h'⟩

/-- A matching step allows either label pair from the link to witness a site. -/
def witness {L : ℕ} (h : Links α L) (R : Rule α) : Rule α where
  valid S p := ∃ i, R.valid S (h.left p i) ∧ R.valid S (h.right p i)
  mono hST hx := by obtain ⟨i,ha,hb⟩ := hx; exact ⟨i,R.mono hST ha,R.mono hST hb⟩

def meet (R S : Rule α) : Rule α where
  valid A p := R.valid A p ∧ S.valid A p
  mono h hx := ⟨R.mono h hx.1,S.mono h hx.2⟩

/-- Two link lists normally consist of distinct incident witness pairs. -/
def step {L : ℕ} (h g : Links α L) (R : Rule α) := meet (witness h R) (witness g R)

structure Factory (α Ω : Type*) [Fintype Ω] (R : Rule α) (a b cost : ℝ) where
  gate : Gate α Ω a b
  pool : Ω → Finset α
  size : (𝔼 w, ((pool w).card : ℝ)) ≤ cost
  valid : ∀ p w, gate.score p w ≠ 0 → R.valid (pool w) p

private def unionPool [DecidableEq α] (S : Ω → Finset α) (T : Ψ → Finset α) : Ω × Ψ → Finset α :=
    fun w => S w.1 ∪ T w.2

private theorem unionCost [DecidableEq α] [Fintype Ω] [Nonempty Ω] [Fintype Ψ] [Nonempty Ψ]
    {D E : ℝ} {S : Ω → Finset α} {T : Ψ → Finset α}
    (h : (𝔼 w, ((S w).card : ℝ)) ≤ D) (j : (𝔼 w, ((T w).card : ℝ)) ≤ E) :
    (𝔼 w, ((unionPool S T w).card : ℝ)) ≤ D+E := by
  calc
    _ ≤ 𝔼 w : Ω × Ψ, (((S w.1).card : ℝ)+(T w.2).card) := by
      apply av_le; intro w; exact_mod_cast card_union_le ..
    _ = (𝔼 w,(↑(S w).card:ℝ))+(𝔼 w,(↑(T w).card:ℝ)) := by
      rw [Finset.expect_add_distrib,av_prod,av_prod]
      simp
    _ ≤ _ := add_le_add h j

def leafFactory [DecidableEq α] [Fintype α] (K : ℕ) [NeZero K] :
    Factory α (α → Fin K) leaf 1 K ((Fintype.card α : ℝ) / K) where
  gate := localGate α K
  pool w := univ.filter (fun x => w x = 0)
  size := by
    simp only [← Finset.sum_boole (R := ℝ), Finset.expect_sum_comm]
    have hc : (K:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne K
    calc
      _ = ∑ _x : α, (1:ℝ)/K := by
        apply Finset.sum_congr rfl; intro x _
        rw [av_eval x (fun z : Fin K => if z=0 then (1:ℝ) else 0), Fintype.expect_eq_sum_div_card]
        simp
      _ ≤ _ := by simp [div_eq_mul_inv]
  valid p w h := by
    change p ∈ univ.filter (fun x => w x = 0)
    by_contra hn; simp at hn
    exact h (by simp [localGate,hn])

def Factory.link [DecidableEq α] [Fintype Ω] [Nonempty Ω] {a b D : ℝ}
    {L : ℕ} [NeZero L] (h : Links α L) (ha : 0≤a) (hb : 0≤b)
    {R : Rule α} (F : Factory α Ω R a b D) :
    Factory α (Ω × Ω) (witness h R) (ca L a b) (cb L a b) (D+D) where
  gate := linkGate h ha hb F.gate
  pool := unionPool F.pool F.pool
  size := unionCost F.size F.size
  valid p w hp := by
    obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_expect_ne_zero hp
    have h' : F.gate.score (h.left p i) w.1 * F.gate.score (h.right p i) w.2 ≠ 0 := hi
    exact ⟨i,R.mono subset_union_left (F.valid _ _ (mul_ne_zero_iff.mp h').1),
             R.mono subset_union_right (F.valid _ _ (mul_ne_zero_iff.mp h').2)⟩

private def Factory.both [DecidableEq α] [Fintype Ω] [Nonempty Ω] [Fintype Ψ] [Nonempty Ψ]
    {a b c d D E : ℝ} {R S : Rule α} (F : Factory α Ω R a b D) (G : Factory α Ψ S c d E) :
    Factory α (Ω × Ψ) (meet R S) (a*c) (b*d) (D+E) where
  gate := Erdos104.Seed.both F.gate G.gate
  pool := unionPool F.pool G.pool
  size := unionCost F.size G.size
  valid p w h := by
    have h' : F.gate.score p w.1 * G.gate.score p w.2 ≠ 0 := h
    exact ⟨R.mono subset_union_left (F.valid _ _ (mul_ne_zero_iff.mp h').1),
             S.mono subset_union_right (G.valid _ _ (mul_ne_zero_iff.mp h').2)⟩

def Factory.step [DecidableEq α] [Fintype Ω] [Nonempty Ω] {a b D : ℝ}
    {L : ℕ} [NeZero L] (h g : Links α L) (ha : 0≤a) (hb : 0≤b)
    {R : Rule α} (F : Factory α Ω R a b D) :=
    (F.link h ha hb).both (F.link g ha hb)

noncomputable def bad [Fintype α] (R : Rule α) (S : Finset α) : Finset α := by
  classical exact univ.filter (fun p => ¬R.valid S p)

private lemma Factory.failure [DecidableEq α] [Fintype α] [Fintype Ω] [Nonempty Ω]
    {a b D : ℝ} {R : Rule α} (F : Factory α Ω R a b D) :
    (𝔼 w, ((bad R (F.pool w)).card : ℝ)) ≤ (Fintype.card α : ℝ)*(b-1) := by
  classical
  simp only [bad, ← Finset.sum_boole (R := ℝ), Finset.expect_sum_comm]
  calc
    _ ≤ ∑ _p : α, (b-1) := by
      apply Finset.sum_le_sum; intro p _
      calc
        _ ≤ 𝔼 w, (F.gate.score p w-1)^2 := by
          apply av_le; intro w
          by_cases hp : R.valid (F.pool w) p
          · simp [hp,sq_nonneg]
          · have hz : F.gate.score p w = 0 := not_not.mp (mt (F.valid p w) hp)
            simp [hp,hz]
        _ = (𝔼 w, F.gate.score p w * F.gate.score p w) - 2 + 1 := by
          have hsq (x:ℝ) : (x-1)^2=x*x-(x+x)+1 := by ring
          simp only [hsq,Finset.expect_add_distrib,Finset.expect_sub_distrib, F.gate.mean, av_const]; norm_num
        _ ≤ _ := by linarith [F.gate.diag p]
    _ = _ := by simp; ring

theorem Factory.extract [DecidableEq α] [Fintype α] [Fintype Ω] [Nonempty Ω]
    {a b D : ℝ} {R : Rule α} (F : Factory α Ω R a b D) {v : ℝ} (hv : 0 ≤ v) :
    ∃ S : Finset α, S.card + v*(bad R S).card ≤ D + v*(Fintype.card α)*(b-1) := by
  let f := fun w : Ω => ((F.pool w).card : ℝ) + v*(bad R (F.pool w)).card
  obtain ⟨w,_,hw⟩ := Finset.exists_le_of_expect_le (s:=univ) (f:=f) univ_nonempty le_rfl
  refine ⟨_,hw.trans ?_⟩
  dsimp only [f]; rw [Finset.expect_add_distrib,← Finset.mul_expect]
  calc
    _ ≤ D + v * (Fintype.card α * (b - 1)) := add_le_add F.size (mul_le_mul_of_nonneg_left F.failure hv)
    _ = _ := by ring

private lemma scale_pow {t : ℝ} (h0 : 0≤t) (h1 : t≤1) (j : ℕ) : t^(j+1) ≤ t := by
  rw [pow_succ]; simpa using (mul_le_mul_of_nonneg_right (pow_le_one₀ h0 h1 (n:=j)) h0)

private lemma num_bound {k l : ℝ} (hk : 1 ≤ k) (hl : k^5 ≤ l) :
    let a := 1 + 2*k^3/l
    let b := 1 + k^6/l
    (a^4+b^4/l)^2 ≤ 1+9408/k := by
  dsimp
  have kpos : 0<k := by linarith
  have lpos : 0<l := lt_of_lt_of_le (by positivity) hl
  let t := 1/k
  have h0 : 0≤t := by dsimp [t]; positivity
  have h1 : t≤1 := by dsimp [t]; rw [div_le_iff₀ kpos]; simpa
  have a : 1+2*k^3/l≤1+2*t := by
    apply add_le_add_right
    calc
      _ ≤ 2*k^3/k^5 := div_le_div_of_nonneg_left (by positivity) (by positivity) hl
      _ = 2/k^2 := by field_simp
      _ ≤ _ := by
        dsimp [t]; rw [← div_eq_mul_one_div (2:ℝ)]; apply div_le_div_of_nonneg_left (by norm_num) kpos
        nlinarith [sq_nonneg (k-1)]
  have b : 1+k^6/l≤2*k := by
    calc
      _ ≤ 1+k^6/k^5 := by gcongr
      _ = 1+k := by field_simp
      _ ≤ _ := by linarith
  have A := pow_le_pow_left₀ (by positivity) a 4
  have B := pow_le_pow_left₀ (by positivity) b 4
  have Ab : (1+2*k^3/l)^4 ≤ 1+80*t := A.trans <| by
    calc
      _ = 1+8*t+24*t^2+32*t^3+16*t^4 := by ring
      _ ≤ _ := by linarith only [show t^2 ≤ t from scale_pow h0 h1 1,show t^3 ≤ t from scale_pow h0 h1 2,show t^4 ≤ t from scale_pow h0 h1 3]
  have Bb : (1+k^6/l)^4/l ≤ 16*t := by
    calc
      _ ≤ (2*k)^4/k^5 := by gcongr
      _ = _ := by dsimp [t]; field_simp; ring
  have C : (1+2*k^3/l)^4+(1+k^6/l)^4/l ≤ 1+96*t := by linarith
  calc
    _ ≤ (1+96*t)^2 := pow_le_pow_left₀ (by positivity) C _
    _ ≤ 1+9408*t := by nlinarith [scale_pow h0 h1 1]
    _ = _ := by dsimp [t]; ring

/-- If every site has two link lists of length `L≥k⁵`, a pool of size
`O(n/k³)` determines all but `O(n/k)` roots in two successive steps of
matching-pair witnesses. No geometry is assumed. -/
theorem sparse_two_layers [DecidableEq α] [Fintype α] {k L : ℕ}
    (hk : 1 ≤ k) (hl : k^5 ≤ L) (h g : Links α L) :
    ∃ S : Finset α, S.card*k^3 + (bad (step h g (step h g leaf)) S).card*k
      ≤ 9424*Fintype.card α := by
  have hkp : 0<k := hk
  have hLp : 0<L := lt_of_lt_of_le (by positivity) hl
  let : NeZero L := ⟨Nat.ne_of_gt hLp⟩
  let : NeZero (k^3) := ⟨by positivity⟩
  let F := leafFactory (α:=α) (k^3)
  let T := F.step h g (by norm_num) (by positivity)
  let U := T.step h g (by dsimp [ca]; positivity) (by dsimp [cb]; positivity)
  obtain ⟨S,hS⟩ := U.extract (v:=1/(k:ℝ)^2) (by positivity)
  refine ⟨S,?_⟩
  let A : ℝ := 1+2*(k:ℝ)^3/L
  let B : ℝ := 1+(k:ℝ)^6/L
  let N : ℝ := Fintype.card α
  let M : ℝ := (bad (step h g (step h g leaf)) S).card
  have hD : (A^4+B^4/L)^2 ≤ 1+9408/k := num_bound (by exact_mod_cast hk) (by exact_mod_cast hl)
  change _ + _ * M ≤ _ + _ * N * _ at hS
  dsimp only [ca,cb] at hS
  norm_cast at hS
  push_cast at hS
  have hr : 0 < (k:ℝ) := by positivity
  have hS' : S.card+M/k^2 ≤ 16*N/k^3+N/k^2*((A^4+B^4/L)^2-1) := by
    convert hS using 1 <;> (try dsimp only [A,B,N]) <;> ring
  have hle := mul_le_mul_of_nonneg_left (sub_le_sub_right hD 1) (show 0≤N/k^2 by dsimp [N];positivity)
  have hS'' : (S.card:ℝ)+M/k^2 ≤ 9424*N/k^3 := by
    calc
      _ ≤ _ := hS'
      _ ≤ 16*N/k^3+N/k^2*(1+9408/k-1) := by linarith
      _ = _ := by field_simp; ring
  have final := (le_div_iff₀ (show (0:ℝ)<k^3 by positivity)).1 hS''
  have hh : ((S.card:ℝ)+M/k^2)*k^3 = S.card*(k:ℝ)^3+M*k := by field_simp
  rw [hh] at final
  dsimp [M,N] at final
  exact_mod_cast final


/-- Failure as a numerical indicator for a given site. -/
noncomputable def miss (R : Rule α) (S : Finset α) (p : α) : ℝ := by
  classical exact if R.valid S p then 0 else 1

/-- Sitewise, the failure probability is bounded by the variance. -/
theorem Factory.fail_one [Fintype Ω] [Nonempty Ω] {a b D : ℝ} {R : Rule α}
    (F : Factory α Ω R a b D) (p : α) : (𝔼 w, miss R (F.pool w) p) ≤ b-1 := by
  classical
  calc
    _ ≤ 𝔼 w, (F.gate.score p w-1)^2 := by
      apply av_le; intro w
      by_cases hp : R.valid (F.pool w) p
      · simp [miss,hp,sq_nonneg]
      · have hz : F.gate.score p w = 0 := not_not.mp (mt (F.valid p w) hp)
        simp [miss,hp,hz]
    _ = (𝔼 w, F.gate.score p w * F.gate.score p w) - 2 + 1 := by
      have hsq (x:ℝ) : (x-1)^2=x*x-(x+x)+1 := by ring
      simp only [hsq,Finset.expect_add_distrib,Finset.expect_sub_distrib, F.gate.mean, av_const]; norm_num
    _ ≤ _ := by linarith [F.gate.diag p]

/-- A seed distribution with uniform failure bound. -/
structure Sampler (α Ω : Type*) [Fintype Ω] (R : Rule α) (D ε : ℝ) where
  pool : Ω → Finset α
  size : (𝔼 w, ((pool w).card : ℝ)) ≤ D
  fail : ∀ p, (𝔼 w, miss R (pool w) p) ≤ ε

private lemma miss_nonneg (R : Rule α) (S : Finset α) (p : α) : 0 ≤ miss R S p := by
  classical unfold miss; split <;> norm_num

/-- Taking the union of independent samples multiplies the failure bounds. -/
def Sampler.add [DecidableEq α] [Fintype Ω] [Nonempty Ω] [Fintype Ψ] [Nonempty Ψ]
    {R : Rule α} {D ε D' ε' : ℝ} (F : Sampler α Ω R D ε) (G : Sampler α Ψ R D' ε')
    (he : 0 ≤ ε) : Sampler α (Ω × Ψ) R (D+D') (ε*ε') where
  pool := unionPool F.pool G.pool
  size := unionCost F.size G.size
  fail p := by
    classical
    calc
      _ ≤ 𝔼 w : Ω × Ψ, miss R (F.pool w.1) p * miss R (G.pool w.2) p := by
        apply av_le; intro w
        by_cases h : R.valid (unionPool F.pool G.pool w) p
        · simpa [miss,h] using (mul_nonneg (miss_nonneg R (F.pool w.1) p) (miss_nonneg R (G.pool w.2) p))
        · have h1 := mt (@R.mono (F.pool w.1) (unionPool F.pool G.pool w) p subset_union_left) h
          have h2 := mt (@R.mono (G.pool w.2) (unionPool F.pool G.pool w) p subset_union_right) h
          simp [miss,h,h1,h2]
      _ = _ := av_sep (fun t => miss R (F.pool t) p) (fun t => miss R (G.pool t) p)
      _ ≤ _ := mul_le_mul (F.fail p) (G.fail p) (Finset.expect_nonneg (fun _ _ => miss_nonneg ..)) he

/-- Every site admits at least one certificate with at most `r` leaves. -/
def BoundedCert (R : Rule α) (r : ℕ) : Prop := ∀ p, ∃ S : Finset α, S.card ≤ r ∧ R.valid S p

theorem bounded_leaf [DecidableEq α] : BoundedCert (leaf (α:=α)) 1 := by
  intro p; exact ⟨{p},by simp,by simp [leaf]⟩

theorem BoundedCert.witness [DecidableEq α] {r L : ℕ} [NeZero L]
    {R : Rule α} (br : BoundedCert R r) (h : Links α L) : BoundedCert (witness h R) (r+r) := by
  intro p
  obtain ⟨S,hS,hp⟩ := br (h.left p 0)
  obtain ⟨T,hT,hq⟩ := br (h.right p 0)
  exact ⟨S ∪ T,(card_union_le ..).trans <| add_le_add hS hT,
      0, R.mono subset_union_left hp, R.mono subset_union_right hq⟩

private theorem BoundedCert.meet [DecidableEq α] {r s : ℕ} {R Q : Rule α}
    (br : BoundedCert R r) (bq : BoundedCert Q s) : BoundedCert (meet R Q) (r+s) := by
  intro p
  obtain ⟨S,hS,hp⟩ := br p
  obtain ⟨T,hT,hq⟩ := bq p
  exact ⟨S ∪ T,(card_union_le ..).trans <| add_le_add hS hT,
      R.mono subset_union_left hp, Q.mono subset_union_right hq⟩

theorem BoundedCert.step [DecidableEq α] {r L : ℕ} [NeZero L]
    {R : Rule α} (br : BoundedCert R r) (h g : Links α L) : BoundedCert (step h g R) (4*r) := by
  rw [show 4*r = (r+r)+(r+r) by omega]
  exact (br.witness h).meet (br.witness g)

/-- A site-cost bound turns small expected failure probability into a seed
    of the stated total size covering *every* site. -/
theorem Sampler.complete [DecidableEq α] [Fintype α] [Fintype Ω] [Nonempty Ω]
    {R : Rule α} {D ε : ℝ} (F : Sampler α Ω R D ε) {r : ℕ} (hr : BoundedCert R r) :
    ∃ S : Finset α, (∀ p, R.valid S p) ∧ (S.card : ℝ) ≤ D+r*Fintype.card α*ε := by
  classical
  have hb : ∀ w, ((bad R (F.pool w)).card : ℝ) = ∑ p, miss R (F.pool w) p := by
    intro; simp only [bad,← Finset.sum_boole (R:=ℝ)]; congr 1
    ext; simp [miss,ite_not]
  have hsize : (𝔼 w, ((bad R (F.pool w)).card : ℝ)) ≤ Fintype.card α*ε := by
    simp only [hb,Finset.expect_sum_comm]; exact (Finset.sum_le_sum (fun p _ => F.fail p)).trans_eq (by simp)
  let cost := fun w => ((F.pool w).card : ℝ) + r*(bad R (F.pool w)).card
  have hcost : (𝔼 w, cost w) ≤ D + r*Fintype.card α*ε := by
    dsimp only [cost]; rw [Finset.expect_add_distrib, ← Finset.mul_expect, mul_assoc]
    exact add_le_add F.size <| mul_le_mul_of_nonneg_left hsize (by positivity)
  obtain ⟨w,_,hw⟩ := Finset.exists_le_of_expect_le univ_nonempty hcost
  choose Y hY hY' using hr
  let B := bad R (F.pool w)
  refine ⟨F.pool w ∪ B.biUnion Y,?_,?_⟩
  · intro p
    by_cases H : p ∈ B
    · exact R.mono ((subset_biUnion_of_mem Y H).trans subset_union_right) (hY' _)
    · simp [B,bad] at H; exact R.mono subset_union_left H
  · have hx := (card_union_le (F.pool w) (B.biUnion Y)).trans
              (Nat.add_le_add_left (card_biUnion_le_card_mul B Y r fun p _ => hY p) _)
    exact (show (((F.pool w) ∪ B.biUnion Y).card : ℝ) ≤ cost w from by
      dsimp only [cost]; rw [mul_comm]; exact_mod_cast hx).trans hw

private theorem Sampler.triple_complete [DecidableEq α] [Fintype α] [Fintype Ω] [Nonempty Ω]
    {R : Rule α} {D ε : ℝ} (F : Sampler α Ω R D ε) (he : 0 ≤ ε) {r : ℕ} (hr : BoundedCert R r) :
    ∃ S : Finset α, (∀ p, R.valid S p) ∧ (S.card : ℝ) ≤ D+D+D+r*Fintype.card α*(ε*ε*ε) :=
  ((F.add F he).add F (mul_nonneg he he)).complete hr

/-- A sparse seed captures *all* roots of two successive matching-pair layers,
    with cost `O(n/k³)` whenever `L ≥ k⁵`. -/
theorem sparse_two_layers_complete [DecidableEq α] [Fintype α] {k L : ℕ}
    (hk : 1 ≤ k) (hl : k^5 ≤ L) (h g : Links α L) :
    ∃ S : Finset α, (∀ p, (step h g (step h g leaf)).valid S p) ∧
      S.card*k^3 ≤ (48+16*9408^3)*Fintype.card α := by
  have hkp : 0<k := hk
  have hLp : 0<L := lt_of_lt_of_le (by positivity) hl
  let : NeZero L := ⟨Nat.ne_of_gt hLp⟩
  let : NeZero (k^3) := ⟨by positivity⟩
  let F := leafFactory (α:=α) (k^3)
  let T := F.step h g (by norm_num) (by positivity)
  let U := T.step h g (by dsimp [ca]; positivity) (by dsimp [cb]; positivity)
  let N : ℝ := Fintype.card α
  let e : ℝ := 9408/k
  let P : Sampler α _ (step h g (step h g leaf)) (16*N/k^3) e :=
    { pool := U.pool
      size := by convert U.size using 1; simp only [N,Nat.cast_pow]; ring
      fail := fun p => (U.fail_one p).trans (by
        have hD := num_bound (k:=(k:ℝ)) (l:=(L:ℝ)) (by exact_mod_cast hk) (by exact_mod_cast hl)
        dsimp only at hD
        dsimp only [e,ca,cb]; norm_cast; push_cast
        apply sub_le_iff_le_add.mpr
        exact (le_of_eq (by ring)).trans (hD.trans_eq (add_comm ..))) }
  have he : 0 ≤ e := by dsimp only [e]; positivity
  obtain ⟨S,hS,hsize⟩ := P.triple_complete he ((bounded_leaf.step h g).step h g)
  refine ⟨S,hS,?_⟩
  have hp : 0 < (k:ℝ) := by positivity
  have hbound : (S.card:ℝ) ≤ ((48:ℝ)+16*9408^3)*N/k^3 := by
    apply hsize.trans
    dsimp only [e,N]; push_cast; field_simp; norm_num; ring_nf; rfl
  have hS' := (le_div_iff₀ (show (0:ℝ)<k^3 by positivity)).1 hbound
  dsimp only [N] at hS'; exact_mod_cast hS'

end
end Erdos104.Seed
