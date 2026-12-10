import FormalConjecturesUtil

/-! Finite squared-energy bound for arbitrary pruning/partition trees, and a
row-wise discrepancy criterion for two children with oppositely signed rank
gaps. No measure theory or information inequalities are needed. -/

namespace RowEnergy23
open Finset
noncomputable section
local instance {p : Prop} : Decidable p := Classical.propDecidable p
set_option linter.style.longLine false

variable {Ω H G : Type*} [DecidableEq H] [DecidableEq G]

def fib (s : Finset Ω) (p : Ω → H) (i : H) := s.filter fun x => p x = i

























variable {A B : Type*} [DecidableEq A] [DecidableEq B]

private lemma nat_l1 (s : Finset ℕ) (h : 0∉s) : s.card^2 ≤ 2*(∑ k∈s, k) := by
  induction s using induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hs : 0∉s := fun h0 => h (mem_insert_of_mem h0)
    have hap : 0<a := by
      by_contra! ham
      have : a=0 := by omega
      subst a
      exact h (mem_insert_self ..)
    have hu : s ⊆ Ico 1 a := fun x hx => mem_Ico.mpr ⟨by
      have : x≠0 := fun he => hs (he ▸ hx)
      omega, ha x hx⟩
    have hn := card_le_card hu
    simp only [Nat.card_Ico] at hn
    have ha' : a∉s := fun m => (lt_irrefl _ (ha a m))
    simp only [card_insert_of_notMem ha',sum_insert ha']
    have hh := ih hs
    have : s.card+1≤a := by omega
    nlinarith

omit [DecidableEq B] in
/-- Distinct ordered pairs with positive integer rank gap must transport a
quadratic total rank. Only the right endpoint ranks need to be injective. -/
theorem signed_rank (X : Finset A) (Y : Finset B) (E : Finset (A×B)) (hE : E ⊆ X×ˢY)
    (f : A → ℕ) (g : B → ℕ) (hg : Set.InjOn g (Y : Set B))
    (hpos : ∀ p∈E, f p.1 < g p.2) :
    (E.card:ℝ)^2 ≤ 2*X.card*∑ p∈E, ((g p.2:ℝ)-f p.1) := by
  classical
  let d (p : A×B) := g p.2-f p.1
  let S (x : A) := E.filter fun p => p.1=x
  have rowbound (x) : ((S x).card:ℝ)^2 ≤ 2*∑ p∈S x, (d p:ℝ) := by
    have hd : Set.InjOn d (S x : Set (A×B)) := by
      intro p hp q hq he
      have hp' := mem_filter.mp hp
      have hq' := mem_filter.mp hq
      have hp0 := hpos p hp'.1
      have hq0 := hpos q hq'.1
      have hy' : p.1=q.1 := hp'.2.trans hq'.2.symm
      apply Prod.ext hy'
      apply hg (mem_product.mp (hE hp'.1)).2 (mem_product.mp (hE hq'.1)).2
      dsimp only [d] at he
      rw [hy'] at he hp0
      omega
    have h0 : 0 ∉ (S x).image d := by
      rintro hz
      obtain ⟨p,hp,hdp⟩ := mem_image.mp hz
      have := hpos p (mem_filter.mp hp).1
      dsimp only [d] at hdp
      omega
    have hh := nat_l1 _ h0
    rw [card_image_of_injOn hd, sum_image hd] at hh
    exact_mod_cast hh
  have hmap : ∀ p∈E, p.1∈X := fun p hp => (mem_product.mp (hE hp)).1
  have hcard : E.card = ∑ x∈X, (S x).card := card_eq_sum_card_fiberwise hmap
  have hdim : (E.card:ℝ) = ∑ x∈X, ((S x).card:ℝ) := by exact_mod_cast hcard
  have hsum : ∑ x∈X, ∑ p∈S x, (d p:ℝ) = ∑ p∈E, ((g p.2:ℝ)-f p.1) := by
    rw [sum_fiberwise_of_maps_to hmap]
    exact sum_congr rfl fun p hp => Nat.cast_sub (hpos _ hp).le
  rw [hdim]
  calc
    _ ≤ (X.card:ℝ) * ∑ x∈X, ((S x).card:ℝ)^2 := sq_sum_le_card_mul_sum_sq
    _ ≤ (X.card:ℝ) * ∑ x∈X, (2*∑ p∈S x, (d p:ℝ)) := by gcongr with x; exact rowbound x
    _ = _ := by rw [← mul_sum,hsum]; ring


/-- Multiplicity at vertex `x`, divided by the size `z` of the partner
component (not the number of rich edges). -/
def rate {U V : Type*} [DecidableEq V] (E : Finset U) (p : U → V) (z : ℝ) (x : V) : ℝ :=
  (fib E p x).card / z

lemma sum_rate {U V : Type*} [DecidableEq V] (E : Finset U) (p : U → V) (X : Finset V) (z : ℝ)
    (h : ∀ e∈E, p e∈X) (f : V → ℝ) :
    ∑ x∈X, f x * rate E p z x = (∑ e∈E, f (p e))/z := by
  rw [← sum_fiberwise_of_maps_to' h f, sum_div]
  exact sum_congr rfl fun x _ => by simp [rate,fib]; ring

def err {U : Type*} (X : Finset U) (v d : U → ℝ) := ∑ x∈X, (v x-d x)^2

lemma err_nonneg {U : Type*} (R : Finset U) (P Q : U → ℝ) : 0≤err R P Q := sum_nonneg fun _ _ => sq_nonneg _

def obs {U : Type*} (X : Finset U) (f v d : U → ℝ) := ∑ x∈X, f x*(v x-d x)

lemma obs_sq {U : Type*} (X : Finset U) (f v d : U → ℝ) {L : ℝ} (h : ∀x∈X, |f x|≤L) :
    (obs X f v d)^2 ≤ (X.card:ℝ)*L^2*err X v d := by
  have hsq : ∑ x∈X, (f x)^2 ≤ X.card * L^2 := by
    have : ∀ x∈X, (f x)^2 ≤ L^2 := by
      intro x hx
      have := (sq_le_sq₀ (abs_nonneg (f x)) ((abs_nonneg _).trans (h _ hx))).2 (h _ hx)
      simpa using this
    simpa using sum_le_sum this
  exact (sum_mul_sq_le_sq_mul_sq X f (fun x => v x-d x)).trans
    (mul_le_mul_of_nonneg_right hsq (sum_nonneg fun _ _ => sq_nonneg _))

private lemma obs_diff {U : Type*} (X : Finset U) (f u v d : U → ℝ) :
    obs X f u d - obs X f v d = (∑ x∈X, f x*u x) - ∑ x∈X, f x*v x := by
  simp only [obs,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

/-- Purely finite endpoint splitting: if all pairs in E have increasing
integer rank, and those in D have decreasing rank, the combined squared
row-rate errors across the two children and two red slots are large whenever
E is dense. Parent row rates `da,db` are entirely arbitrary. -/
theorem opposite_rank_increment (X : Finset A) (Y : Finset B) (E D : Finset (A×B))
    (hE : E⊆X×ˢY) (hD : D⊆X×ˢY) (f : A → ℕ) (g : B → ℕ) (hg : Set.InjOn g (Y : Set B))
    (ep : ∀ p∈E, f p.1 < g p.2) (dp : ∀ p∈D, g p.2 ≤ f p.1)
    (N z w : ℝ) (hz : 0 < z) (hw : 0≤w) (hzN : z≤N) (hX : X.card≤N) (hY : Y.card≤N)
    (hfN : ∀ x∈X, (f x:ℝ) ≤ 2*N) (hgN : ∀ y∈Y, (g y:ℝ) ≤ 2*N) (da : A → ℝ) (db : B → ℝ) :
    (E.card:ℝ)^4 ≤ 64 * N^7 *
    (err X (rate E Prod.fst z) da + err X (rate D Prod.fst w) da +
     err Y (rate E Prod.snd z) db + err Y (rate D Prod.snd w) db) := by
  let F (x:A) : ℝ := f x
  let G (y:B) : ℝ := g y
  let delta (p:A×B) := G p.2 - F p.1
  let eu := rate E Prod.fst z
  let ev := rate E Prod.snd z
  let du := rate D Prod.fst w
  let dv := rate D Prod.snd w
  let J := (∑ p∈E, delta p)/z - (∑ p∈D, delta p)/w
  have hNp : 0≤N := hz.le.trans hzN
  have hpos : 0≤(∑ p∈E, delta p) := sum_nonneg fun p hp => by
    change 0 ≤ (g p.2:ℝ) - (f p.1:ℝ)
    exact sub_nonneg.mpr (by exact_mod_cast (ep p hp).le)
  have hneg : (∑ p∈D, delta p) /w ≤0 := div_nonpos_of_nonpos_of_nonneg (sum_nonpos fun p hp =>
    sub_nonpos.mpr (show (g p.2:ℝ) ≤ (f p.1:ℝ) by exact_mod_cast dp p hp)) hw
  have hj : (∑ p∈E, delta p)/z ≤ J := by unfold J; linarith
  have hJ : 0≤J := (div_nonneg hpos hz.le).trans hj
  have hscale : (E.card:ℝ)^2 ≤ (2*N^2)*J := by
    have hd : (∑ p∈E, delta p) ≤ z*J := by simpa [mul_comm] using (div_le_iff₀ hz).mp hj
    calc
      _ ≤ 2*X.card*∑ p∈E, delta p := signed_rank X Y E hE f g hg ep
      _ ≤ (2*N)*(N*J) := by gcongr; exact hd.trans (by gcongr)
      _ = _ := by ring
  have repr : J = (obs Y G ev db - obs Y G dv db) - (obs X F eu da - obs X F du da) := by
    rw [obs_diff,obs_diff, sum_rate _ _ _ _ (fun p hp => (mem_product.mp (hE hp)).2),
      sum_rate _ _ _ _ (fun p hp => (mem_product.mp (hD hp)).2),
      sum_rate _ _ _ _ (fun p hp => (mem_product.mp (hE hp)).1),
      sum_rate _ _ _ _ (fun p hp => (mem_product.mp (hD hp)).1)]
    simp only [J,delta,sum_sub_distrib, sub_div]; ring
  have hxbound (u : A→ℝ) : (obs X F u da)^2 ≤ N*(2*N)^2*err X u da :=
    (obs_sq X F u da (fun x hx => (abs_of_nonneg (Nat.cast_nonneg _)).trans_le (hfN x hx))).trans
      (by gcongr; exact sum_nonneg fun _ _ => sq_nonneg _)
  have hybound (v : B→ℝ) : (obs Y G v db)^2 ≤ N*(2*N)^2*err Y v db :=
    (obs_sq Y G v db (fun y hy => (abs_of_nonneg (Nat.cast_nonneg _)).trans_le (hgN y hy))).trans
      (by gcongr; exact sum_nonneg fun _ _ => sq_nonneg _)
  have hsos (a b c d : ℝ) : ((a-b)-(c-d))^2 ≤ 4*(a^2+b^2+c^2+d^2) := by
    nlinarith [sq_nonneg (a+b),sq_nonneg (a+c),sq_nonneg (a-d),sq_nonneg (b-c),sq_nonneg (b+d),sq_nonneg (c+d)]
  let W := err X eu da + err X du da + err Y ev db + err Y dv db
  have hJ2 : J^2 ≤ (16*N^3)*W := by
    rw [repr]
    apply (hsos ..).trans
    dsimp only [W]
    nlinarith [hxbound eu, hxbound du, hybound ev, hybound dv]
  calc
    _ = ((E.card:ℝ)^2)^2 := by ring
    _ ≤ ((2*N^2)*J)^2 := (sq_le_sq₀ (sq_nonneg _) (by positivity)).2 hscale
    _ = (4*N^4)*J^2 := by ring
    _ ≤ (4*N^4)*(16*N^3*W) := by gcongr
    _ = _ := by dsimp only [W,eu,ev,du,dv]; ring


/-- Min-degree plus the signed-rank test forces a positive (linear in scale)
row-density energy change even if one of the children is sparse or empty.
Here `N` is the maximum parent slot size, and `b` is a uniform lower bound
on component fractions, normalized degrees, and the positive child's partner
slot fraction `z/N`. -/
theorem sign_split_gain (X : Finset A) (Y : Finset B) (E D : Finset (A×B))
    (hE : E⊆X×ˢY) (hD : D⊆X×ˢY) (f : A → ℕ) (g : B → ℕ) (hg : Set.InjOn g (Y : Set B))
    (ep : ∀ p∈E, f p.1 < g p.2) (dp : ∀ p∈D, g p.2 ≤ f p.1)
    (N z w b : ℝ) (hN : 0<N) (hb : 0<b) (hb1 : b≤1) (hzN : z≤N) (hw : 0≤w)
    (hzmin : b*N≤z) (hxmin : b*N≤X.card) (hX : X.card≤N) (hY : Y.card≤N)
    (hfN : ∀ x∈X, (f x:ℝ) ≤ 2*N) (hgN : ∀ y∈Y, (g y:ℝ) ≤ 2*N)
    (da : A → ℝ) (db : B → ℝ) (dm : ∀x∈X, b≤da x) :
    b^12*N ≤ 1024 *
    (err X (rate E Prod.fst z) da + err X (rate D Prod.fst w) da +
     err Y (rate E Prod.snd z) db + err Y (rate D Prod.snd w) db) := by
  let W := err X (rate E Prod.fst z) da + err X (rate D Prod.fst w) da +
     err Y (rate E Prod.snd z) db + err Y (rate D Prod.snd w) db
  change _ ≤ 1024 * W
  have hz : 0<z := (mul_pos hb hN).trans_le hzmin
  by_cases hrich : b^3*N^2/2 ≤ E.card
  · have hq := opposite_rank_increment X Y E D hE hD f g hg ep dp N z w hz hw hzN hX hY hfN hgN da db
    change (E.card:ℝ)^4 ≤ 64*N^7*W at hq
    have hh := (pow_le_pow_left₀ (by positivity) hrich 4).trans hq
    have hh' : b^12*N*N^7 ≤ 1024*W*N^7 := by nlinarith only [hh]
    exact (le_of_mul_le_mul_right hh' (pow_pos hN _))
  · have small : (E.card:ℝ)/z ≤ b^2*N/2 := by
      apply (div_le_iff₀ hz).2
      calc
        (E.card:ℝ) ≤ b^3*N^2/2 := (lt_of_not_ge hrich).le
        _ = b^2*N/2*(b*N) := by ring
        _ ≤ _ := by gcongr
    let u := rate E Prod.fst z
    have hmass : ∑ x∈X,u x = E.card / z := by
      have eq' := sum_rate E Prod.fst X z (fun p hp => (mem_product.mp (hE hp)).1) (fun _ => 1)
      simpa [u] using eq'
    have ha : b^2*N ≤ ∑ x∈X, da x := by
      have hx := mul_le_mul_of_nonneg_left hxmin hb.le
      have hs : (X.card:ℝ)*b ≤ ∑ x∈X, da x := by simpa using sum_le_sum dm
      nlinarith
    have ht : b^2*N/2 ≤ ∑ x∈X, (da x-u x) := by rw [sum_sub_distrib,hmass]; linarith
    have hu : ∑ x∈X,(da x-u x)^2 = err X u da := by
      exact sum_congr rfl fun _ _ => by ring
    have hj := @sq_sum_le_card_mul_sum_sq _ ℝ _ _ _ _ X (fun x => da x-u x)
    rw [hu] at hj
    have he : 0≤err X u da := sum_nonneg fun _ _ => sq_nonneg _
    have hd := ((pow_le_pow_left₀ (by positivity) ht 2).trans hj).trans (mul_le_mul_of_nonneg_right hX he)
    have hd' : b^4*N*N ≤ (4*err X u da)*N := by nlinarith only [hd]
    have hd'' := le_of_mul_le_mul_right hd' hN
    have hpow : b^12≤b^4 := pow_le_pow_of_le_one hb.le hb1 (by decide : 4≤12)
    have ew : err X u da ≤ W := by
      dsimp only [W,u]
      linarith [err_nonneg X (rate D Prod.fst w) da, err_nonneg Y (rate E Prod.snd z) db, err_nonneg Y (rate D Prod.snd w) db]
    exact (mul_le_mul_of_nonneg_right hpow hN.le).trans (hd''.trans (by linarith))

end
end RowEnergy23
