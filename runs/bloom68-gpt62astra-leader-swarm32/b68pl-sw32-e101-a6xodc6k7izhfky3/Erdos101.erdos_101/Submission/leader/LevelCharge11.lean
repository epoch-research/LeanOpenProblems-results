import Submission.VeroneseSampler11

/-! LevelCharge11. -/

namespace Erdos101.LevelSample
open Finset Function BigOperators
noncomputable section
open scoped Classical
variable {I V Z : Type*} [Fintype I] [Nonempty I] [Fintype V] [Fintype Z]

structure Levels (I V Z : Type*) (c : V → I → I → ℕ) where
  ball : Z → Finset I
  loc : Z → V
  depth : Z → ℕ
  positive : ∀ z, 0 < depth z
  unique : ∀ z z' i, i ∈ ball z → i ∈ ball z' → loc z = loc z' → depth z = depth z' → z = z'
  within : ∀ z x y, x ∈ ball z → y ∈ ball z → y ≠ x → depth z ≤ c (loc z) x y
  exists_iff : ∀ v x y, x ≠ y → ∀ l ∈ Icc 1 (c v x y),
    ∃ z, loc z = v ∧ depth z = l ∧ x ∈ ball z ∧ y ∈ ball z

namespace Levels
variable {c : V → I → I → ℕ} (D : Levels I V Z c)

def together (B : Finset I) (x y : I) : ℕ := if x ∈ B ∧ y ∈ B ∧ x ≠ y then 1 else 0

def visible {m : ℕ} (B : Finset I) (a : Fin m → I) (x : I) : ℕ :=
  if x ∈ B ∧ ∃ j, a j ∈ B.erase x then 1 else 0

omit [Fintype I] [Nonempty I] in
lemma seen_cast {m : ℕ} (B : Finset I) (a : Fin m → I) (x : I) :
    seen B a x = (visible B a x : ℝ) := by simp [seen,visible]

omit [Fintype I] [Nonempty I] [Fintype V] in
lemma count_together (v : V) (x y : I) (hdiag : c v x x = 0) :
    ∑ z ∈ univ.filter (D.loc · = v), together (D.ball z) x y = c v x y := by
  classical
  by_cases e : x = y
  · subst y; simp [together,hdiag]
  rw [show (∑ z ∈ univ.filter (D.loc · = v), together (D.ball z) x y) =
    #((univ.filter (D.loc · = v)).filter (fun z => x ∈ D.ball z ∧ y ∈ D.ball z)) by simp [together,e]]
  rw [←show #(Icc 1 (c v x y)) = c v x y by simp]
  apply card_bij (fun z _ => D.depth z)
  · intro z hz; simp only [mem_filter,mem_univ,true_and] at hz
    exact mem_Icc.mpr ⟨D.positive z,hz.1 ▸ D.within z x y hz.2.1 hz.2.2 (Ne.symm e)⟩
  · intro a ha b hb hab; simp only [mem_filter,mem_univ,true_and] at ha hb
    exact D.unique a b x ha.2.1 hb.2.1 (ha.1.trans hb.1.symm) hab
  · intro l hl; obtain ⟨z,hz,hd,hx,hy⟩ := D.exists_iff v x y e l hl
    exact ⟨z,by simp [hz,hx,hy],hd⟩

omit [Fintype I] [Nonempty I] [Fintype V] in
lemma count_visible {m : ℕ} (v : V) (x : I) (a : Fin m → I) :
    ∑ z ∈ univ.filter (D.loc · = v), visible (D.ball z) a x ≤ univ.sup (fun j => c v x (a j)) := by
  classical
  simp only [visible,sum_boole,Nat.cast_id]
  rw [←show #(Icc 1 (univ.sup fun j => c v x (a j))) = univ.sup (fun j => c v x (a j)) by simp]
  apply card_le_card_of_injOn D.depth
  · intro z hz; simp only [coe_filter,Set.mem_ofPred_eq,mem_filter,mem_univ,true_and] at hz
    rcases hz with ⟨hl,hx,j,hj⟩
    rw [mem_erase] at hj
    exact mem_Icc.mpr ⟨D.positive z,(hl ▸ D.within z x (a j) hx hj.2 hj.1).trans (Finset.le_sup (f:=fun j => c v x (a j)) (mem_univ j))⟩
  · intro z hz z' hz' he
    simp only [coe_filter,Set.mem_ofPred_eq,mem_filter,mem_univ,true_and] at hz hz'
    exact D.unique z z' x hz.2.1 hz'.2.1 (hz.1.trans hz'.1.symm) he

def prior {m : ℕ} (c' : Fin m → Fin m → ℕ) (j : Fin m) : ℕ :=
  (univ.filter (· < j)).sup (c' j)

def score {m : ℕ} (c : V → I → I → ℕ) (w : V → ℕ) (a : Fin m → I) : ℕ :=
  ∑ v, w v * ∑ j, prior (fun s t => c v (a s) (a t)) j

omit [Fintype I] [Nonempty I] in
lemma sees_le {m r : ℕ} (T : Finset Z) (a : Fin m → I) (b : Fin r → I) (w : V → ℕ) :
    ∑ z ∈ T, w (D.loc z)*∑ j, visible (D.ball z) a (b j) ≤ score c w (Fin.append a b) := by
  classical
  calc
    _ ≤ ∑ z, w (D.loc z)*∑ j, visible (D.ball z) a (b j) := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = ∑ v, w v * ∑ j, ∑ z ∈ univ.filter (D.loc · = v), visible (D.ball z) a (b j) := by
      rw [←sum_fiberwise univ D.loc]
      apply sum_congr rfl; intro v _; rw [sum_comm,mul_sum]; apply sum_congr rfl; intro z hz
      rw [(mem_filter.mp hz).2]
    _ ≤ _ := by
      apply sum_le_sum; intro v _; apply Nat.mul_le_mul_left
      rw [Fin.sum_univ_add]; apply le_add_of_le_right; apply sum_le_sum; intro j _
      apply (D.count_visible v (b j) a).trans; apply Finset.sup_le; intro t _
      apply le_trans _ (Finset.le_sup (f:=fun i => c v (Fin.append a b (Fin.natAdd m j)) (Fin.append a b i))
        (b:=Fin.castAdd r t) (mem_filter.mpr ⟨mem_univ _,by change t.val < m+j.val; omega⟩))
      simp

omit [Fintype I] [Nonempty I] in
lemma score_coarse {m : ℕ} (a : Fin m → I) (w : V → ℕ) (H : ℕ)
    (pair : ∀ x y, ∑ v, w v*c v x y ≤ 2*H) : score c w a ≤ m*m*(2*H) := by
  classical
  calc
    _ ≤ ∑ v, w v * ∑ j : Fin m, ∑ t : Fin m, c v (a j) (a t) := by
      apply sum_le_sum; intro v _; apply Nat.mul_le_mul_left; apply sum_le_sum; intro j _
      apply Finset.sup_le; intro t _; exact single_le_sum (f:=fun t => c v (a j) (a t)) (fun _ _ => Nat.zero_le _) (mem_univ t)
    _ = ∑ j : Fin m, ∑ t : Fin m, ∑ v, w v*c v (a j) (a t) := by
      simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _; rw [sum_comm]
    _ ≤ ∑ j : Fin m, ∑ t : Fin m, 2*H := by
      gcongr with j _ t _; apply pair
    _ = _ := by simp [mul_assoc]


def lightSet (m : ℕ) : Finset Z := univ.filter (fun z => 2*m*(D.ball z).card ≤ Fintype.card I)
def lightMass (m : ℕ) (w : V → ℕ) : ℝ :=
  ∑ z ∈ D.lightSet m, (w (D.loc z) : ℝ)*pairMass (D.ball z)

lemma light_score {m r : ℕ} (w : V → ℕ) : (m:ℝ)*r*D.lightMass m w ≤
    2*(𝔼 a : Fin (m+r) → I, (score c w a : ℝ)) := by
  classical
  let T := D.lightSet m
  have E := batch_lower (Z:=↥T) (fun z => D.ball z.1) (fun z => w (D.loc z.1)) m r
    (by intro z; exact (mem_filter.mp z.2).2)
  have sm (f : Z → ℝ) : ∑ z : T, f (z : Z) = ∑ z ∈ T, f z := (sum_subtype T (fun _ => Iff.rfl) f).symm
  rw [sm (fun z => (w (D.loc z):ℝ)*pairMass (D.ball z))] at E
  apply E.trans; apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ (𝔼 a : Fin m → I, 𝔼 b : Fin r → I, (score c w (Fin.append a b) : ℝ)) := by
      apply expect_le_expect; intro a _; apply expect_le_expect; intro b _
      simp_rw [seen_cast]; rw [sm (fun z => (w (D.loc z):ℝ)*∑ j, (visible (D.ball z) a (b j) : ℝ))]; exact_mod_cast D.sees_le T a b w
    _ = _ := by
      rw [←exp_prod (fun p : (Fin m → I) × (Fin r → I) => (score c w (Fin.append p.1 p.2) : ℝ))]
      exact Fintype.expect_equiv (Fin.appendEquiv m r) _ _ (fun _ => rfl)

lemma light_bound {K : Type*} [Field K] [DecidableEq K] {d m r : ℕ}
    {ex : Fin (m+r) → Fin (d+1) × Fin (d+1)} (he : Injective ex)
    (w : V → ℕ) (x y : I → K) (p : ℝ) (hp : 0 ≤ p) (H : ℕ)
    (curve : ∀ g : MvPolynomial (Fin 2) K, g ≠ 0 → g.totalDegree ≤ 2*d →
      (𝔼 i, if MvPolynomial.eval ![x i,y i] g = 0 then (1:ℝ) else 0) ≤ p)
    (pair : ∀ i j, ∑ v, w v*c v i j ≤ 2*H)
    (good : ∀ a : Fin (m+r) → I, (Matrix.of (fun j => vec ex (x (a j)) (y (a j)))).det ≠ 0 →
        score c w a ≤ 2*d*(m+r)*H) :
    (m:ℝ)*r*D.lightMass m w ≤ 4*H*(d*(m+r)+(m+r)^3*p) := by
  classical
  let det := fun a : Fin (m+r) → I => (Matrix.of (fun j => vec ex (x (a j)) (y (a j)))).det
  let G : ℕ := 2*d*(m+r)*H
  let B : ℕ := (m+r)*(m+r)*(2*H)
  have es : (𝔼 a, if det a = 0 then (1:ℝ) else 0) ≤ (m+r:ℕ)*p := avg_singular he x y p hp curve
  have ub : (𝔼 a : Fin (m+r) → I, (score c w a : ℝ)) ≤ G+B*((m+r:ℕ)*p) := by
    calc
      _ ≤ 𝔼 a : Fin (m+r) → I, ((G:ℝ)+B*(if det a = 0 then (1:ℝ) else 0)) := by
        apply expect_le_expect; intro a _; split_ifs with h
        · simp only [mul_one]; apply le_add_of_nonneg_of_le (Nat.cast_nonneg G)
          exact_mod_cast score_coarse a w H pair
        · simpa using (show (score c w a : ℝ) ≤ G by exact_mod_cast good a h)
      _ ≤ _ := by rw [expect_add_distrib,←mul_expect,Fintype.expect_const]; gcongr
  have ht := (D.light_score w (m:=m) (r:=r)).trans (mul_le_mul_of_nonneg_left ub (by norm_num : (0:ℝ) ≤ 2))
  apply ht.trans_eq; dsimp [G,B]; push_cast; ring

omit [Nonempty I] in
lemma mean_together (B : Finset I) : (𝔼 x, 𝔼 y, (together B x y : ℝ)) = pairMass B := by
  classical
  let p : ℝ := (B.card-1 : ℕ) / (Fintype.card I : ℝ)
  have eqv (x : I) : (𝔼 y, (together B x y : ℝ)) = if x ∈ B then p else 0 := by
    by_cases e : x ∈ B
    · rw [if_pos e]
      have eqw (y : I) : (together B x y : ℝ) = (if y ∈ B.erase x then (1:ℝ) else 0) := by
        simp [together,e,mem_erase,and_comm,ne_comm]
      simp_rw [eqw]; rw [avg_mem,mul_one,freq,card_erase_of_mem e]
    · simp [e,together]
  simp_rw [eqv]; rw [avg_mem]; rfl

lemma total_mass (w : V → ℕ) (hdiag : ∀ v x, c v x x = 0) (H : ℕ)
    (pair : ∀ x y, ∑ v, w v*c v x y ≤ 2*H) :
    ∑ z, (w (D.loc z) : ℝ)*pairMass (D.ball z) ≤ 2*H := by
  classical
  simp_rw [←mean_together,mul_expect]
  rw [←expect_sum_comm]; simp_rw [←expect_sum_comm]
  calc
    _ ≤ (𝔼 x : I, 𝔼 y : I, (2*(H:ℝ))) := by
      apply expect_le_expect; intro x _; apply expect_le_expect; intro y _
      have eqv : ∑ z, w (D.loc z)*together (D.ball z) x y = ∑ v, w v*c v x y := by
        rw [←sum_fiberwise univ D.loc]; apply sum_congr rfl; intro v _
        rw [←D.count_together v x y (hdiag v x),mul_sum]; apply sum_congr rfl; intro z hz
        rw [(mem_filter.mp hz).2]
      exact_mod_cast eqv.le.trans (pair x y)
    _ = _ := by simp

lemma heavy_unit (m : ℕ) (hn : 2*m ≤ Fintype.card I) (B : Finset I)
    (hB : Fintype.card I < 2*m*B.card) : 1 ≤ 8*(m:ℝ)^2*pairMass B := by
  have hn₀ : 0 < Fintype.card I := Fintype.card_pos
  have hb : 2 ≤ B.card := by by_contra! h; have := Nat.mul_le_mul_left (2*m) (show B.card ≤ 1 by omega); omega
  have N : (0:ℝ) < Fintype.card I := by exact_mod_cast hn₀
  have P : (Fintype.card I : ℝ) ≤ 2*m*B.card := by exact_mod_cast le_of_lt hB
  have hb' : (2:ℝ) ≤ B.card := by exact_mod_cast hb
  have U : (B.card : ℝ)-1 ≥ B.card/2 := by linarith
  rw [pairMass,freq,Nat.cast_sub (by omega : 1 ≤ B.card),Nat.cast_one]
  field_simp
  nlinarith [sq_nonneg ((2*(m:ℝ)*B.card)),
    mul_self_le_mul_self (le_of_lt N) P,
    mul_le_mul_of_nonneg_left U (by positivity : 0 ≤ 8*(m:ℝ)^2*B.card)]

lemma heavy_weight (m : ℕ) (w : V → ℕ) (hdiag : ∀ v x, c v x x = 0) (H : ℕ)
    (pair : ∀ x y, ∑ v, w v*c v x y ≤ 2*H) (hn : 2*m ≤ Fintype.card I) :
    ∑ z ∈ (D.lightSet m)ᶜ, (w (D.loc z) : ℝ) ≤ 16*(m:ℝ)^2*H := by
  classical
  calc
    _ ≤ ∑ z ∈ (D.lightSet m)ᶜ, (8*(m:ℝ)^2)*(w (D.loc z)*pairMass (D.ball z)) := by
      apply sum_le_sum; intro z hz
      have hB : Fintype.card I < 2*m*(D.ball z).card := by simpa [lightSet] using hz
      have h := mul_le_mul_of_nonneg_left (heavy_unit m hn _ hB) (Nat.cast_nonneg (w (D.loc z)) : (0:ℝ) ≤ _)
      linarith
    _ ≤ ∑ z, (8*(m:ℝ)^2)*(w (D.loc z)*pairMass (D.ball z)) := by
      apply sum_le_univ_sum_of_nonneg; intro z; dsimp [pairMass,freq]; positivity
    _ ≤ _ := by rw [←mul_sum]; nlinarith [mul_le_mul_of_nonneg_left (D.total_mass w hdiag H pair) (by positivity : (0:ℝ) ≤ 8*m^2)]


variable {A : Type*} [Fintype A]

def mixed (b u v : A → I) (B : Finset I) : Finset A :=
  univ.filter (fun a => b a ∈ B ∧ ¬(u a ∈ B ↔ v a ∈ B))

def delta (B : Finset I) (i j t : I) : ℝ := |(together B t i : ℝ)-together B t j|

def variation (c : V → I → I → ℕ) (w : V → ℕ) (b u v : A → I) : ℝ :=
  ∑ a, ∑ p, (w p : ℝ)*|(c p (b a) (u a) : ℝ) - c p (b a) (v a)|

omit [Fintype I] [Nonempty I] in
lemma variation_le (w : V → ℕ) (b u v : A → I) (hdiag : ∀ v x, c v x x = 0) :
    variation c w b u v ≤ ∑ z, (w (D.loc z) : ℝ)*∑ a, delta (D.ball z) (u a) (v a) (b a) := by
  classical
  simp_rw [mul_sum]; rw [sum_comm]; apply sum_le_sum; intro a _
  rw [←sum_fiberwise univ D.loc]; apply sum_le_sum; intro p _
  let T := univ.filter (D.loc · = p)
  have hl (i : I) : (c p (b a) i : ℝ) = ∑ z ∈ T, (together (D.ball z) (b a) i : ℝ) := by
    exact_mod_cast (D.count_together p (b a) i (hdiag p (b a))).symm
  rw [hl,hl,←sum_sub_distrib]
  calc
    _ ≤ (w p : ℝ)* ∑ z ∈ T, delta (D.ball z) (u a) (v a) (b a) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg (w p)); apply abs_sum_le_sum_abs
    _ = _ := by rw [mul_sum]; apply sum_congr rfl; intro z hz; rw [(mem_filter.mp hz).2]

omit [Nonempty I] in
lemma reuse_one (b u : A → I) (U : ℕ)
    (h : ∀ i j, #(univ.filter (fun a => b a = i ∧ u a = j)) ≤ U)
    (B : Finset I) : ∑ a, (together B (b a) (u a) : ℝ) ≤ U*(Fintype.card I : ℝ)^2*pairMass B := by
  classical
  let g := fun a => (b a,u a)
  let q := fun p : I × I => (together B p.1 p.2 : ℝ)
  have counts : ∑ a, q (g a) ≤ (U : ℝ) * ∑ p, q p := by
    rw [←sum_fiberwise univ g,mul_sum]; apply sum_le_sum; intro p _
    calc
      _ = ∑ a ∈ univ.filter (g · = p), q p := by
        apply sum_congr rfl; intro a ha; rw [(mem_filter.mp ha).2]
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]; apply mul_le_mul_of_nonneg_right
        · exact_mod_cast (show #(univ.filter (g · = p)) ≤ U by simpa [g,Prod.ext_iff] using h p.1 p.2)
        · exact Nat.cast_nonneg _
  apply counts.trans_eq; rw [Fintype.sum_prod_type]; dsimp [q]
  have hX := mean_together B
  simp_rw [Fintype.expect_eq_sum_div_card] at hX
  rw [←sum_div] at hX
  by_cases e : Fintype.card I = 0
  · have hz : IsEmpty I := Fintype.card_eq_zero_iff.mp e; simp
  · field_simp [e] at hX; rw [hX]; ring

omit [Fintype I] [Nonempty I] in
lemma pair_delta (B : Finset I) (i j t : I) : delta B i j t ≤ (together B t i : ℝ) + together B t j :=
  (abs_sub_le (together B t i : ℝ) 0 (together B t j : ℝ)).trans_eq (by simp)

omit [Fintype I] [Nonempty I] in
lemma mixed_delta (b u v : A → I) (sep₁ : ∀ a, b a ≠ u a) (sep₂ : ∀ a, b a ≠ v a) (B : Finset I) :
    (∑ a, delta B (u a) (v a) (b a)) = #(mixed b u v B) := by
  classical
  rw [mixed,←Finset.sum_boole]; apply sum_congr rfl; intro a _
  by_cases e : b a ∈ B <;> by_cases f : u a ∈ B <;> by_cases g : v a ∈ B <;> simp [together,delta,e,f,g,sep₁,sep₂]

omit [Nonempty I] in
lemma split_charge (w : V → ℕ) (b u v : A → I) (m E U : ℕ) (hdiag : ∀ v x, c v x x = 0)
    (sep₁ : ∀ a, b a ≠ u a) (sep₂ : ∀ a, b a ≠ v a)
    (re₁ : ∀ i j, #(univ.filter (fun a => b a = i ∧ u a = j)) ≤ U)
    (re₂ : ∀ i j, #(univ.filter (fun a => b a = i ∧ v a = j)) ≤ U)
    (rare : ∀ z ∉ D.lightSet m, #(mixed b u v (D.ball z)) ≤ E) :
    variation c w b u v ≤ 2*U*(Fintype.card I : ℝ)^2*D.lightMass m w +
                              E * ∑ z ∈ (D.lightSet m)ᶜ, (w (D.loc z) : ℝ) := by
  classical
  apply (D.variation_le w b u v hdiag).trans
  rw [←sum_add_sum_compl (D.lightSet m)]; apply add_le_add
  · rw [lightMass,mul_sum]; apply sum_le_sum; intro z _
    have h : ∑ a, delta (D.ball z) (u a) (v a) (b a) ≤ 2*U*(Fintype.card I : ℝ)^2 * pairMass (D.ball z) := by
      calc
        _ ≤ ∑ a, ((together (D.ball z) (b a) (u a) : ℝ) + together (D.ball z) (b a) (v a)) :=
          sum_le_sum fun a _ => pair_delta _ _ _ _
        _ ≤ _ := by rw [sum_add_distrib]; linarith [reuse_one b u U re₁ (D.ball z),reuse_one b v U re₂ (D.ball z)]
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (w (D.loc z)) : (0:ℝ) ≤ _)]
  · rw [mul_sum]; apply sum_le_sum; intro z hz; rw [mixed_delta b u v sep₁ sep₂,mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast rare z (by simpa using hz)) (Nat.cast_nonneg _)

lemma discrepancy_bound {K : Type*} [Field K] [DecidableEq K] {d m r : ℕ}
    {ex : Fin (m+r) → Fin (d+1) × Fin (d+1)} (he : Injective ex)
    (w : V → ℕ) (x y : I → K) (p : ℝ) (hp : 0 ≤ p) (H E U : ℕ) (b u v : A → I)
    (hn : 2*m ≤ Fintype.card I) (hdiag : ∀ v x, c v x x = 0)
    (sep₁ : ∀ a, b a ≠ u a) (sep₂ : ∀ a, b a ≠ v a)
    (re₁ : ∀ i j, #(univ.filter (fun a => b a = i ∧ u a = j)) ≤ U)
    (re₂ : ∀ i j, #(univ.filter (fun a => b a = i ∧ v a = j)) ≤ U)
    (rare : ∀ z ∉ D.lightSet m, #(mixed b u v (D.ball z)) ≤ E)
    (curve : ∀ g : MvPolynomial (Fin 2) K, g ≠ 0 → g.totalDegree ≤ 2*d →
      (𝔼 i, if MvPolynomial.eval ![x i,y i] g = 0 then (1:ℝ) else 0) ≤ p)
    (pair : ∀ i j, ∑ v, w v*c v i j ≤ 2*H)
    (good : ∀ a : Fin (m+r) → I, (Matrix.of (fun j => vec ex (x (a j)) (y (a j)))).det ≠ 0 →
        score c w a ≤ 2*d*(m+r)*H) :
    (m:ℝ)*r*variation c w b u v ≤ 8*U*(Fintype.card I : ℝ)^2 * H * (d*(m+r)+(m+r)^3*p) + 16*E*m^3*r*H := by
  have l := D.light_bound he w x y p hp H curve pair good
  have h := D.heavy_weight m w hdiag H pair hn
  have s := D.split_charge w b u v m E U hdiag sep₁ sep₂ re₁ re₂ rare
  linarith only [mul_le_mul_of_nonneg_left l (by positivity : (0:ℝ) ≤ 2*U*(Fintype.card I : ℝ)^2),
    mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ) ≤ E*m*r),
    mul_le_mul_of_nonneg_left s (by positivity : (0:ℝ) ≤ m*r)]

end Levels
end
end Erdos101.LevelSample
