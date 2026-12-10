import Submission.Proof.Core5

/-! # Uniform finite weights for models of any fixed sieve dimension

The *same* two weights work for all functions `g p ≤ κ/p`, `0 ≤ g p ≤ 1`,
including those with zero survival at one of the tiny primes. In particular,
two simultaneous slots at distance divisible by an arbitrary set of the mask
primes may use these weights without recomputing the bank.
-/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.DimCore5
open Finset Core5
noncomputable section

def Density (κ : ℕ) (P : Finset ℕ) (g : ℕ → ℝ) :=
  ∀ p ∈ P,g p ∈ Set.Icc 0 1 ∧ g p ≤ κ * recp p

structure Cert (κ : ℕ) (b : Bank) (P : Finset ℕ) (t δ : ℝ) : Prop where
  thin : b.Thin
  supp : b.Supported P t
  sand : ∀ h : ℕ → ℝ, (∀ p ∈ P,h p ∈ Set.Icc 0 1) → b.Sand P h
  model : ∀ g : ℕ → ℝ, Density κ P g → b.Relative P g δ

lemma Cert.pair {κ : ℕ} {b c : Bank} {P Q : Finset ℕ} {t z δ η : ℝ} (hPQ : Disjoint P Q)
    (hb : Cert κ b P t δ) (hc : Cert κ c Q z η) : Cert κ (b.pair P Q c) (P∪Q) (t+z) (δ+η) := by
  refine ⟨Bank.pair_thin hb.thin hc.thin,Bank.pair_support hPQ hb.supp hc.supp,?_,?_⟩
  · intro h hx
    have h1 : ∀ p ∈ P,h p ∈ Set.Icc 0 1 := fun _ h' => hx _ (mem_union_left _ h')
    have h2 : ∀ p ∈ Q,h p ∈ Set.Icc 0 1 := fun _ h' => hx _ (mem_union_right _ h')
    exact Bank.pair_sand hPQ (mass_nonneg _ _ h1) (mass_nonneg _ _ h2) (hb.sand _ h1) (hc.sand _ h2)
  · intro g hg
    have h1 : Density κ P g := fun _ h => hg _ (mem_union_left _ h)
    have h2 : Density κ Q g := fun _ h => hg _ (mem_union_right _ h)
    have h1' := fun p h => (h1 p h).1
    have h2' := fun p h => (h2 p h).1
    exact Bank.pair_relative hPQ ((mass_nonneg _ _ h1').trans (hb.sand _ h1').1)
      ((mass_nonneg _ _ h2').trans (hc.sand _ h2').1) (hb.model g h1) (hc.model g h2)

lemma price0 (κ : ℕ) : Cert κ (block 0) ∅ 0 0 := by
  refine ⟨block_thin _,good_empty.supp,good_empty.sand,fun g _ => ?_⟩
  simp [Bank.Relative,block,ev,layer]

def err (A : ℝ) (k : ℕ) : ℝ := Real.exp (2*A) * (A^(2*k+1)/(2*k+1).factorial)

lemma exp_bound (P : Finset ℕ) (g : ℕ → ℝ) (hg : ∀ p ∈ P,g p ∈ Set.Icc 0 (1/2:ℝ)) :
    Real.exp (-2 * ∑ p ∈ P,g p) ≤ mass P g := by
  rw [mul_sum,Real.exp_sum]
  apply prod_le_prod (fun _ _ => (Real.exp_pos _).le)
  intro p h
  obtain ⟨h0,h1⟩ := hg p h
  set x := g p
  have hx : 0 < 1-x := by linarith
  rw [←Real.exp_log hx, Real.exp_le_exp]
  apply LE.le.trans _ (Real.one_sub_inv_le_log_of_pos hx)
  rw [le_sub_comm, ←one_div,div_le_iff₀ hx]
  nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1)]

lemma one_block (P : Finset ℕ) (k : ℕ) (A : ℝ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ P,g p ∈ Set.Icc 0 (1/2:ℝ)) (hA : ∑ p ∈ P,g p ≤ A) :
    (block k).Relative P g (err A k) := by
  have hu := (block_sand P g k (fun p h => ⟨(hg p h).1,(hg p h).2.trans (by norm_num)⟩)).1
  have hlow : Real.exp (-(2*A)) ≤ ev P (block k).upper g :=
    (Real.exp_le_exp.mpr (by linarith : -(2*A) ≤ -2*(∑ p ∈ P,g p))).trans ((exp_bound P g hg).trans hu)
  have hmul : 1 ≤ Real.exp (2*A) * ev P (block k).upper g := by
    rw [←show Real.exp (2*A) * Real.exp (-(2*A)) = 1 by rw [←Real.exp_add]; simp]
    exact mul_le_mul_of_nonneg_left hlow (Real.exp_pos _).le
  have hnon := sum_nonneg (fun p h => (hg p h).1)
  have hA0 := hnon.trans hA
  set R : ℝ := A ^ (2*k+1)/(2*k+1).factorial
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hw : ev P (block k).width g ≤ R := (le_div_iff₀ (by positivity : 0 < ((2*k+1).factorial:ℝ))).mpr
      ((layer_bound P g (fun p h => (hg p h).1) _).trans (pow_le_pow_left₀ hnon hA _))
  change ev P (block k).width g ≤ (Real.exp (2*A)*R)*ev P (block k).upper g
  calc _ ≤ R := hw
       _ = R*1 := (mul_one _).symm
       _ ≤ R*(Real.exp (2*A)*_) := mul_le_mul_of_nonneg_left hmul hR
       _ = _ := by ring

lemma big_cert (κ k : ℕ) (P : Finset ℕ) (y : ℝ) (hy : 1<y) (j : ℕ) (hp : ∀ p ∈ P,p.Prime ∧ 2*κ < p) :
    Cert κ (block (k+j)) (band P y j) (charge y k j) (err (2*κ) (k+j)) := by
  refine ⟨block_thin _,band_support _ _ hy _ _ (fun p h => (hp p h).1),fun h' => block_sand _ h' _,?_⟩
  intro g hg
  apply one_block
  · intro p h
    obtain ⟨hh,hp'⟩ := hp p (mem_filter.mp h).1
    have hh' : 0 < (p:ℝ) := by exact_mod_cast hh.pos
    have h : (κ:ℝ)/p ≤ (1/2:ℝ) := (div_le_iff₀ hh').mpr (by
      have h' : 2*(κ:ℝ) ≤ p := by exact_mod_cast hp'.le
      linarith)
    exact ⟨(hg p ‹p ∈ band P y j›).1.1,(hg p ‹p ∈ band P y j›).2.trans (by simpa [recp,div_eq_mul_inv] using h)⟩
  · calc _ ≤ ∑ p ∈ band P y j, κ*recp p := sum_le_sum fun p h => (hg p h).2
         _ = (κ:ℝ)*σ (band P y j) := (mul_sum ..).symm
         _ ≤ 2*κ := by rw [mul_comm (2:ℝ)]; gcongr; exact band_cap _ _ (zero_lt_one.trans hy).le j fun p h => (hp p h).1

lemma tiny_cert (κ : ℕ) (P : Finset ℕ) (y : ℝ) (hy : 1<y) (hp : ∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ y ∧ p ≤ 2*κ) :
    Cert κ (block (2*κ+1)) P ((2*((2*κ+1:ℕ):ℝ)+1)*Real.log y) 0 := by
  have hcard : P.card ≤ 2*κ+1 := calc
    _ ≤ (range (2*κ+1)).card := card_le_card (fun p h => mem_range.mpr (Nat.lt_succ_of_le (hp p h).2.2))
    _ = _ := card_range _
  refine ⟨block_thin _,block_support P _ (Real.log_pos hy).le (fun p h => Real.log_le_log
    (by exact_mod_cast (hp p h).1.pos) (hp p h).2.1),fun g => block_sand _ g _,?_⟩
  intro g _
  change ev P (layer (2*(2*κ+1)+1)) g ≤ 0 * _
  rw [zero_mul]
  apply le_of_eq (sum_eq_zero (fun D hD => ?_))
  have hDC := card_le_card (mem_powerset.mp hD)
  simp [layer,show D.card ≠ 2*(2*κ+1)+1 by omega]


lemma big_assemble (κ k : ℕ) (P : Finset ℕ) (y : ℝ) (hy : 1<y) (hp : ∀ p ∈ P,p.Prime ∧ 2*κ < p)
    (hu : ∀ p ∈ P,(p:ℝ) ≤ y) (M : ℕ) : ∃ b : Bank, Cert κ b (cumulative P y M)
      (∑ j ∈ range M, charge y k j) (∑ j ∈ range M, err (2*κ) (k+j)) := by
  induction M with
  | zero => simpa [zero_cumulative P y hu] using (show ∃ b : Bank, Cert κ b ∅ 0 0 from ⟨_,price0 _⟩)
  | succ M ih =>
    obtain ⟨b,hb⟩ := ih
    rw [cumulative_step _ _ hy.le,sum_range_succ,sum_range_succ]
    exact ⟨_,Cert.pair (band_disj P y M) hb (big_cert _ _ _ _ hy _ hp)⟩

lemma Cert.tight {κ : ℕ} {P : Finset ℕ} {b : Bank} {t δ ε : ℝ} (hb : Cert κ b P t δ)
    (hε : 0<ε) (hd : δ ≤ min (1/2:ℝ) (ε/2)) {g : ℕ → ℝ} (hg : Density κ P g) :
    |ev P b.upper g - mass P g| ≤ ε*mass P g ∧ |ev P b.lower g - mass P g| ≤ ε*mass P g := by
  have hu := fun p h => (hg p h).1
  set U := ev P b.upper g
  set V := mass P g
  set W := ev P b.width g
  have hU : V ≤ U := (hb.sand _ hu).1
  have hL : U-W ≤ V := (hb.sand _ hu).2
  have hU0 : 0 ≤ U := (mass_nonneg _ _ hu).trans hU
  have hw := hb.model g hg
  change W ≤ δ * U at hw
  have hw' : W ≤ (1/2)*U := hw.trans <| mul_le_mul_of_nonneg_right (hd.trans (min_le_left _ _)) hU0
  have hU2 : U ≤ 2*V := by linarith
  have hW : W ≤ ε*V := hw.trans (.trans (mul_le_mul_of_nonneg_right (hd.trans (min_le_right _ _)) hU0) (by
    nlinarith only [mul_le_mul_of_nonneg_left hU2 hε.le]))
  rw [Bank.ev_lower]
  change |U-V| ≤ ε*V ∧ |U-W-V| ≤ ε*V
  rw [abs_of_nonneg (sub_nonneg.mpr hU),abs_of_nonpos (sub_nonpos.mpr hL)]
  constructor <;> linarith

/-- Universal multilinear bank, with fixed level simultaneous over the model family. -/
theorem family (κ : ℕ) {ε : ℝ} (hε : 0<ε) : ∃ s : ℕ, 0<s ∧ ∀ (y : ℝ), 1 < y → ∀ (P : Finset ℕ),
    (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ y) → ∃ b : Bank,
    b.Thin ∧ b.Supported P ((s:ℝ)*Real.log y) ∧
    (∀ h : ℕ → ℝ,(∀ p ∈ P,h p ∈ Set.Icc 0 1) → b.Sand P h) ∧
    (∀ g : ℕ → ℝ,Density κ P g → |ev P b.upper g - mass P g| ≤ ε*mass P g ∧
      |ev P b.lower g - mass P g| ≤ ε*mass P g) := by
  set A := 2*(κ:ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  set η := min (1/2:ℝ) (ε/2)
  have hη : 0 < η := lt_min (by norm_num) (by linarith)
  obtain ⟨k,hk⟩ := ScalarBlock2.factorial_tail hA (Real.exp_pos (2*A)).le hη
  refine ⟨2*(2*κ+1)+1 + (4*k+6),by omega,?_⟩
  intro y hy P hp
  let Q := P.filter (fun p => p≤2*κ)
  let R := P.filter (fun p => ¬p≤2*κ)
  have hQ : ∀ p ∈ Q,p.Prime ∧ (p:ℝ) ≤ y ∧ p ≤ 2*κ := fun p h =>
    ⟨(hp p (mem_filter.mp h).1).1,(hp p (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have hR : ∀ p ∈ R,p.Prime ∧ 2*κ < p := fun p h => ⟨(hp p (mem_filter.mp h).1).1,lt_of_not_ge (mem_filter.mp h).2⟩
  have hQR : Disjoint Q R := disjoint_left.mpr fun _ h h' => (mem_filter.mp h').2 (mem_filter.mp h).2
  have hUnion : Q ∪ R=P := filter_union_filter_not_eq ..
  obtain ⟨M,hM⟩ := finish_edge y hy
  obtain ⟨b,hb⟩ := big_assemble κ k R y hy hR (fun p h => (hp p (mem_filter.mp h).1).2) M
  rw [last_cumulative _ _ _ (fun p h => (hR p h).1) hM] at hb
  have h := Cert.pair hQR (tiny_cert _ Q _ hy hQ) hb
  rw [hUnion,zero_add] at h
  refine ⟨_,h.thin,?_,h.sand,?_⟩
  · intro D hD h'
    apply (h.supp D hD h').trans
    unfold charge
    rw [←sum_mul, ←add_mul]
    apply mul_le_mul_of_nonneg_right _ (Real.log_pos hy).le
    have hh := ScalarBlock2.level_le k M
    push_cast at hh ⊢
    exact add_le_add_right hh _
  · intro _ hg
    apply h.tight hε _ hg
    have hf := hk k le_rfl (range M) (fun _ => A) (fun _ _ => ⟨hA,le_rfl⟩)
    rw [mul_sum] at hf
    exact hf.le

/-- Euler-density evaluation of an ordinary squarefree divisor weight. -/
def model (P : Finset ℕ) (a : ℕ → ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ d ∈ (den P).divisors,a d * ∏ p ∈ d.primeFactors,g p

lemma raw_family (P : Finset ℕ) (hp : ∀ p ∈ P,p.Prime) (c : Coef) (g : ℕ → ℝ) :
    model P (raw P c) g = ev P c g := by
  rw [model,sum_divs _ hp]
  apply sum_congr rfl
  intro D hD
  rw [raw_den (mem_powerset.mp hD) hp, show (den D).primeFactors=D from
    Nat.primeFactors_prod fun p h => hp p (mem_powerset.mp hD h)]

structure Sieve (κ : ℕ) (P : Finset ℕ) (y : ℝ) (s : ℕ) (ε : ℝ) where
  high : ℕ → ℝ
  low : ℕ → ℝ
  cap : ∀ d, |high d| ≤ 1 ∧ |low d| ≤ 1
  sparse : ∀ d, high d ≠ 0 ∨ low d ≠ 0 → Squarefree d ∧ d ∣ den P ∧ (d:ℝ) ≤ y^s
  high_pt : ∀ T ⊆ P, (if T=∅ then (1:ℝ) else 0) ≤ ∑ d ∈ (den T).divisors,high d
  low_pt : ∀ T ⊆ P, (∑ d ∈ (den T).divisors,low d) ≤ if T=∅ then (1:ℝ) else 0
  means : ∀ g : ℕ → ℝ, Density κ P g →
    |model P high g - mass P g| ≤ ε*mass P g ∧ |model P low g - mass P g| ≤ ε*mass P g

/-- Simultaneous upper/lower ordinary divisor weights for all local hit-densities at most κ/p. -/
theorem universal (κ : ℕ) {ε : ℝ} (hε : 0<ε) : ∃ s : ℕ, 0<s ∧ ∀ (y : ℝ), 1<y → ∀ P : Finset ℕ,
    (∀ p ∈ P,p.Prime ∧ (p:ℝ) ≤ y) → Nonempty (Sieve κ P y s ε) := by
  obtain ⟨s,hs,hc⟩ := family κ hε
  refine ⟨s,hs,?_⟩
  intro y hy P hp
  obtain ⟨b,hthin,hsupp,hsand,hmean⟩ := hc y hy P hp
  have hP : ∀ p ∈ P,p.Prime := fun p h => (hp p h).1
  let hi := raw P b.upper
  let lo := raw P b.lower
  refine ⟨⟨hi,lo,?_,?_,?_,?_,?_⟩⟩
  · intro d
    by_cases h : d ∣ den P
    · simpa only [hi,lo,raw,if_pos h] using And.intro (Bank.abs_upper hthin d.primeFactors) (Bank.abs_lower hthin d.primeFactors)
    · simp [hi,lo,raw,h]
  · intro d h
    by_cases hd : d ∣ den P
    · have hSf := (den_squarefree P hP).squarefree_of_dvd hd
      refine ⟨hSf,hd,?_⟩
      have hD : d.primeFactors ⊆ P := by
        rw [←show (den P).primeFactors=P from Nat.primeFactors_prod hP]
        exact Nat.primeFactors_mono hd (den_pos _ hP).ne'
      have h' : b.upper d.primeFactors ≠ 0 ∨ b.width d.primeFactors ≠ 0 := by
        contrapose! h
        simp [hi,lo,raw,hd,Bank.lower,h]
      have hl := hsupp _ hD h'
      rw [←log_den _ (fun p h => hP p (hD h)),den,Nat.prod_primeFactors_of_squarefree hSf,
        ←Real.log_pow] at hl
      exact (Real.log_le_log_iff (by exact_mod_cast Nat.pos_of_ne_zero hSf.ne_zero)
        (pow_pos (zero_lt_one.trans hy) s)).mp hl
    · simp [hi,lo,raw,hd] at h
  · intro T hT
    rw [←hit_mass hT,show ∑ d ∈ (den T).divisors,hi d = ev P b.upper (hits T) from raw_hit hT hP _]
    exact (hsand _ fun p _ => hit_unit T p).1
  · intro T hT
    rw [←hit_mass hT,show ∑ d ∈ (den T).divisors,lo d = ev P b.lower (hits T) from raw_hit hT hP _,Bank.ev_lower]
    exact (hsand _ fun p _ => hit_unit T p).2
  · intro g hg
    simpa only [hi,lo,raw_family P hP] using hmean g hg


variable {X : Type*}

/-- A finite population `x∈E`, nonnegative population weights `w`, and its set
  `T x` of marked primes. The marked marginal at squarefree `d` is a raw count. -/
def mark (E : Finset X) (w : X → ℝ) (T : X → Finset ℕ) (d : ℕ) : ℝ :=
  ∑ x ∈ E, if d ∣ den (T x) then w x else 0

def obs (E : Finset X) (w : X → ℝ) (T : X → Finset ℕ) (a : ℕ → ℝ) : ℝ :=
  ∑ x ∈ E,w x * ∑ d ∈ (den (T x)).divisors,a d

def emptyMass (E : Finset X) (w : X → ℝ) (T : X → Finset ℕ) : ℝ :=
  ∑ x ∈ E,w x * (if T x = ∅ then 1 else 0)

lemma obs_marks (P : Finset ℕ) (hp : ∀ p ∈ P,p.Prime) (E : Finset X) (w : X → ℝ)
    (T : X → Finset ℕ) (hT : ∀ x ∈ E,T x ⊆ P) (a : ℕ → ℝ) :
    obs E w T a = ∑ d ∈ (den P).divisors,a d * mark E w T d := by
  classical
  unfold obs mark
  simp only [mul_sum]
  rw [sum_comm (s := (den P).divisors)]
  apply sum_congr rfl
  intro x hx
  have htx := hT x hx
  have hn := (den_pos (T x) (fun p h => hp p (htx h))).ne'
  have hdvd := subset_dvd htx
  have h : (den (T x)).divisors ⊆ (den P).divisors := fun _ h' => Nat.mem_divisors.mpr
      ⟨(Nat.mem_divisors.mp h').1.trans hdvd,(den_pos _ hp).ne'⟩
  calc _ = ∑ d ∈ (den (T x)).divisors,a d * (if d ∣ den (T x) then w x else 0) := by
         apply sum_congr rfl; intro d hd; rw [if_pos (Nat.mem_divisors.mp hd).1,mul_comm]
       _ = _ := sum_subset h (by
         intro d _ hd
         simp [show ¬d ∣ den (T x) from fun h' => hd (Nat.mem_divisors.mpr ⟨h',hn⟩)])

lemma price_bound {P : Finset ℕ} (hp : ∀ p ∈ P,p.Prime) (E : Finset X) (w : X → ℝ)
    (T : X → Finset ℕ) (hT : ∀ x ∈ E,T x ⊆ P) (g a : ℕ → ℝ) {H e Y : ℝ}
    (he : 0 ≤ e) (hY : 0 ≤ Y) (ha : ∀ d,|a d| ≤ 1) (hsupp : ∀ d,a d ≠ 0 → (d:ℝ) ≤ Y)
    (test : ∀ d ∈ (den P).divisors,(d:ℝ) ≤ Y →
      |mark E w T d - H*∏ p ∈ d.primeFactors,g p| ≤ e) :
    |obs E w T a - H*model P a g| ≤ Y*e := by
  rw [obs_marks P hp _ _ _ hT,model,mul_sum,←sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  let S := ((den P).divisors).filter (fun d : ℕ => (d:ℝ) ≤ Y)
  have hsub : S ⊆ Icc 1 ⌊Y⌋₊ := by
    intro d hd
    obtain ⟨h,h'⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors h,Nat.le_floor h'⟩
  have hc : (S.card:ℝ) ≤ Y :=
    (Nat.cast_le.mpr ((card_le_card hsub).trans_eq (by rw [Nat.card_Icc];omega) : S.card ≤ ⌊Y⌋₊)).trans (Nat.floor_le hY)
  calc _ ≤ ∑ d ∈ (den P).divisors,if (d:ℝ) ≤ Y then e else 0 := by
         apply sum_le_sum
         intro d hd
         rw [mul_left_comm H (a d),←mul_sub,abs_mul]
         by_cases ad : a d=0
         · simp only [ad,abs_zero,zero_mul]; split_ifs <;> positivity
         · have hY' := hsupp d ad
           rw [if_pos hY']
           exact (mul_le_mul_of_nonneg_right (ha d) (abs_nonneg _)).trans (by simpa using test d hd hY')
       _ = S.card * e := by rw [←sum_filter]; simp [S]
       _ ≤ _ := mul_le_mul_of_nonneg_right hc he

/-- Finite comparison to the independent no-hit probability, from low-level empirical marginals.
  The endpoint loss is `y^s e` even when the full primorial is larger than the observed population. -/
theorem Sieve.compare {κ s : ℕ} {P : Finset ℕ} {ε y H e : ℝ} (B : Sieve κ P y s ε)
    (hp : ∀ p ∈ P,p.Prime) (hy : 0 ≤ y) (hH : 0 ≤ H) (he : 0 ≤ e)
    (E : Finset X) (w : X → ℝ) (hw : ∀ x ∈ E,0 ≤ w x) (T : X → Finset ℕ) (hT : ∀ x ∈ E,T x ⊆ P)
    (g : ℕ → ℝ) (hg : Density κ P g) (test : ∀ d ∈ (den P).divisors,(d:ℝ) ≤ y^s →
        |mark E w T d - H*∏ p ∈ d.primeFactors,g p| ≤ e) :
    |emptyMass E w T - H*mass P g| ≤ ε*(H*mass P g) + y^s*e := by
  have h1 : emptyMass E w T ≤ obs E w T B.high :=
    sum_le_sum (fun x h => mul_le_mul_of_nonneg_left (B.high_pt _ (hT _ h)) (hw x h))
  have h2 : obs E w T B.low ≤ emptyMass E w T :=
    sum_le_sum (fun x h => mul_le_mul_of_nonneg_left (B.low_pt _ (hT _ h)) (hw x h))
  have h3 := price_bound hp E w T hT g B.high he (pow_nonneg hy s) (fun d => (B.cap d).1)
    (fun d h => (B.sparse d (Or.inl h)).2.2) test
  have h4 := price_bound hp E w T hT g B.low he (pow_nonneg hy s) (fun d => (B.cap d).2)
    (fun d h => (B.sparse d (Or.inr h)).2.2) test
  obtain ⟨hi,lo⟩ := B.means g hg
  rw [abs_le]
  constructor
  · nlinarith only [h2,(abs_le.mp h4).1,mul_le_mul_of_nonneg_left (abs_le.mp lo).1 hH]
  · nlinarith only [h1,(abs_le.mp h3).2,mul_le_mul_of_nonneg_left (abs_le.mp hi).2 hH]

/-- Density of the union of hits for two fixed slots, `1/p` if they coincide mod p and `2/p` otherwise. -/
def two (i j p : ℕ) : ℝ := if i ≡ j [MOD p] then recp p else 2*recp p

lemma two_density (P : Finset ℕ) (hp : ∀ p ∈ P,p.Prime) (i j : ℕ) : Density 2 P (two i j) := by
  intro p h
  obtain ⟨h0,h1⟩ := recp_half (hp p h)
  unfold two
  split_ifs <;> push_cast <;> constructor <;> first | (constructor <;> linarith) | linarith

lemma Sieve.zero_means {κ s : ℕ} {P : Finset ℕ} {ε y : ℝ} (B : Sieve κ P y s ε)
    {g : ℕ → ℝ} (hg : Density κ P g) {p : ℕ} (hp : p ∈ P) (hone : g p = 1) :
    model P B.high g = 0 ∧ model P B.low g = 0 := by
  have hm : mass P g = 0 := prod_eq_zero hp (by simp [hone])
  have h := B.means g hg
  simpa only [hm,sub_zero,mul_zero,abs_nonpos_iff] using h
end
end Erdos970.DimCore5
