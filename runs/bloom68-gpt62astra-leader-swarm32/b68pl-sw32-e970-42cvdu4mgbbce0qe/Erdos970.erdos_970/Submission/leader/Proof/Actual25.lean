import Submission.Proof.Stability25

/-! True consecutive signed intervals as prime-price observation rows. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

noncomputable section
open Stability25 Contract1 Real Finset
open scoped BigOperators Classical
namespace Actual25

def rough (z : ℕ) (a X:ℝ) : Finset ℤ :=
  (Ioc (⌊a⌋:ℤ) ⌊a+X⌋).filter fun b=>∀p∈z.primesLE, ¬ (p:ℤ) ∣ b

def volume (z:ℕ) : ℝ := ∏p ∈ z.primesLE, (1-(p:ℝ)⁻¹)
def obs (z:ℕ) (t a:ℝ) : ℝ := ((rough z a (exp t)).card:ℝ)/exp t

lemma mem_rough {z:ℕ} {a X:ℝ} {x:ℤ} : x ∈ rough z a X ↔
    (a < (x:ℝ) ∧ (x:ℝ) ≤ a+X) ∧ ∀ p∈z.primesLE, ¬ (p:ℤ) ∣ x := by
  simp [rough,Int.floor_lt,Int.le_floor]

private lemma rough_subseq (z:ℕ) (hp:(z+1).Prime) (a X:ℝ) :
    #(rough z a X) = #(rough (z+1) a X)+#(rough z (a/((z+1:ℕ):ℝ)) (X/((z+1:ℕ):ℝ))) := by
  let p := z+1
  have hp' : p.Prime := hp
  have hpR : 0<(p:ℝ) := by exact_mod_cast hp'.pos
  have hpI : (p:ℤ)≠0 := by exact_mod_cast hp'.ne_zero
  have hdiv {q x} (hq:q∈z.primesLE) : (q:ℤ) ∣ (p:ℤ)*x ↔ (q:ℤ) ∣ x := by
    obtain ⟨hqp,hQ⟩ := Nat.mem_primesLE.mp hq
    have hnd : ¬ (q:ℤ)∣(p:ℤ) := by rw [Int.natCast_dvd_natCast,Nat.prime_dvd_prime_iff_eq hQ hp'];dsimp [p];omega
    exact ⟨fun h=>((Nat.prime_iff_prime_int.mp hQ).dvd_or_dvd h).resolve_left hnd,fun h=>dvd_mul_of_dvd_right h _⟩
  have hmul (x:ℤ) : (p:ℤ)*x ∈ rough z a X ↔ x ∈ rough z (a/p) (X/p) := by
    rw [mem_rough,mem_rough]
    simp only [Int.cast_mul,Int.cast_natCast,div_lt_iff₀ hpR, ←add_div,le_div_iff₀ hpR,mul_comm (p:ℝ)]
    exact and_congr_right fun _=>forall_congr' fun q=>forall_congr' fun hq=>not_congr (hdiv hq)
  have htop : rough (z+1) a X = (rough z a X).filter (fun x=>¬(p:ℤ)∣x) := by
    ext x;rw [mem_filter,mem_rough,mem_rough,Nat.primesLE_succ,if_pos hp]
    simp [p];tauto
  have hhit : (rough z a X).filter (fun x=>(p:ℤ)∣x) = (rough z (a/p) (X/p)).image (fun x=>(p:ℤ)*x) := by
    ext x;rw [mem_filter,mem_image]
    constructor
    · rintro ⟨hx,y,rfl⟩;exact ⟨y,(hmul y).mp hx,rfl⟩
    · rintro ⟨y,hy,rfl⟩;exact ⟨(hmul y).mpr hy,dvd_mul_right ..⟩
  have hh := card_filter_add_card_filter_not (s:=rough z a X) (fun x=>(p:ℤ)∣x)
  rw [←htop,hhit,card_image_of_injective _ (mul_right_injective₀ hpI),add_comm] at hh
  exact hh.symm

private lemma rough_same (z:ℕ) (hp:¬(z+1).Prime) (a X:ℝ) : rough (z+1) a X = rough z a X := by
  simp only [rough,Nat.primesLE_succ,if_neg hp]

lemma volume_pos (z:ℕ) : 0 < volume z := by
  apply Finset.prod_pos
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ h)

lemma volume_step (z:ℕ) : volume (z+1) = volume z * (1-(if (z+1).Prime then ((z+1:ℕ):ℝ)⁻¹ else 0)) := by
  unfold volume;rw [Nat.primesLE_succ]; split_ifs with h
  · rw [prod_insert]; · ring
    simp [Nat.mem_primesLE]
  · ring

lemma discrepancy (z : ℕ) (a X:ℝ) (hX:0 ≤ X) : |((rough z a X).card:ℝ)-volume z*X| ≤ 2^z := by
  induction z generalizing a X with
  | zero =>
    simp only [rough,Nat.primesLE_zero,notMem_empty,IsEmpty.forall_iff,implies_true,filter_true_of_mem,
      volume,prod_empty,one_mul,pow_zero]
    have hh := Int.card_Ioc_of_le (a:=⌊a⌋) (b:=⌊a+X⌋) (Int.floor_mono (by linarith : a ≤ a+X))
    have hh' : ((Ioc ⌊a⌋ ⌊a+X⌋).card : ℝ) = (⌊a+X⌋:ℤ)-(⌊a⌋:ℤ) := by exact_mod_cast hh
    rw [hh',abs_le];constructor <;> linarith [Int.floor_le a, Int.floor_le (a+X),Int.lt_floor_add_one a,Int.lt_floor_add_one (a+X)]
  | succ z ih =>
    rw [volume_step]
    by_cases hp : (z+1).Prime
    · rw [if_pos hp]
      let p : ℝ := ((z+1:ℕ):ℝ)
      have hpp : 0<p := by dsimp [p];positivity
      have hrow := rough_subseq z hp a X
      have hh : ((rough z a X).card:ℝ) = ((rough (z+1) a X).card:ℝ) + ((rough z (a/p) (X/p)).card:ℝ) := by exact_mod_cast hrow
      have h := abs_le.mp (ih (a:=a) (X:=X) hX)
      have h' := abs_le.mp (ih (a:=a/p) (X:=X/p) (div_nonneg hX hpp.le))
      change |_-volume z*(1-p⁻¹)*X| ≤ _
      rw [abs_le,pow_succ];rw [div_eq_mul_inv X p] at hh h'
      constructor <;> linarith only [h.1,h'.1,h.2,h'.2,hh]
    · rw [if_neg hp,sub_zero,mul_one,rough_same z hp]
      exact (ih a X hX).trans (by rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0:ℝ)<2) z])

def index (Z j:ℕ) := Z+j+1
def mass (Z j:ℕ) : ℝ := if (index Z j).Prime then (index Z j:ℝ)⁻¹ else 0
def price (r:ℝ) (Z j:ℕ) : ℝ := if (index Z j).Prime then log (index Z j) else r/volume (Z+j)

def observation {δ r:ℝ} (Z:ℕ) (P:Prices δ) (hm:∀j,P.m j=mass Z j) (hl:∀j,P.l j=price r Z j) :
    Observation ℝ P where
  val j t a := obs (Z+j) t a
  child j _ a := a/(index Z j)
  step j t a := by
    rw [hm,hl];unfold obs mass price
    have hp : 0 < (index Z j:ℝ) := by dsimp [index];positivity
    by_cases h : (index Z j).Prime
    · rw [if_pos h,if_pos h,exp_sub,exp_log hp]
      have hcount := rough_subseq (Z+j) h a (exp t)
      let D := (rough (Z+j) (a/(index Z j)) (exp t/(index Z j))).card
      have hcount' : ((rough (Z+j) a (exp t)).card:ℝ)= ((rough (Z+(j+1)) a (exp t)).card:ℝ)+(D:ℝ) := by exact_mod_cast hcount
      change _ = _-(index Z j:ℝ)⁻¹*((D:ℝ)/(exp t / (index Z j:ℝ)))
      field_simp;linarith
    · rw [if_neg h,if_neg h,zero_mul,sub_zero,show Z+(j+1) = (Z+j)+1 by omega,rough_same _ h]

/-- Input form of Mertens' third theorem, including the additive price precision. -/
def Normalization (r:ℝ) : Prop :=
  ∃ K > (0:ℝ), ∀ n:ℕ, 4 ≤ n → |r/volume n - log n| ≤ K

private lemma log_step {n:ℕ} (hn:0<n) : |log ((n:ℝ)+1)-log n| ≤ 1 := by
  have hN : (0:ℝ)<n := by exact_mod_cast hn
  have hN' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hN'' : 0 < (n:ℝ)+1 := by positivity
  rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hN (by linarith))),←log_div hN''.ne' hN.ne']
  apply (log_le_sub_one_of_pos (div_pos hN'' hN)).trans
  have h : ((n:ℝ)+1)/n ≤ 2 := (div_le_iff₀ hN).mpr (by linarith)
  linarith

/-- Choose a single fixed starting wheel. The choice is independent of all
subsequent row lengths and prime cutoffs. -/
theorem prices {r δ:ℝ} (hr:0<r) (hd:0<δ) (hn:Normalization r) :
    ∃ (Z:ℕ) (P:Prices δ), 4 ≤ Z ∧ (∀j,P.w j=volume (Z+j)/r) ∧
      (∀j,P.m j=mass Z j) ∧ (∀j,P.l j=price r Z j) := by
  obtain ⟨K,hK,hK'⟩ := hn
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ha : ∀ᶠ n:ℕ in Filter.atTop, K+4+(K+1)/δ ≤ log n := ht.eventually_ge_atTop _
  have hb : ∀ᶠ n:ℕ in Filter.atTop, δ⁻¹ ≤ (n:ℝ) := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop _
  obtain ⟨Z,hZ⟩ := Filter.eventually_atTop.mp ((ha.and hb).and (Filter.eventually_ge_atTop (4:ℕ)))
  have h4 := (hZ _ le_rfl).2
  let w j := volume (Z+j)/r
  have hw j : 0<w j := div_pos (volume_pos _) hr
  have hN j : |r/volume (Z+j)-log (Z+j:ℕ)| ≤ K := hK' _ (by omega)
  have hfrac j : (w j)⁻¹ = r/volume (Z+j) := by simp [w]
  have hlow j : 4+(K+1)/δ ≤ (w j)⁻¹ := by
    rw [hfrac]; linarith only [(abs_le.mp (hN j)).1,(hZ (Z+j) (by omega)).1.1]
  have hquant j : |price r Z j*w j-1| ≤ (K+1)*w j := by
    unfold price; split_ifs
    · have hlog := log_step (n:=Z+j) (by omega)
      have hrel : |log (index Z j)-r/volume (Z+j)| ≤ K+1 := by
        simp only [index,Nat.cast_add_one] at *
        rw [abs_le];constructor <;> linarith only [(abs_le.mp (hN j)).1,(abs_le.mp (hN j)).2,(abs_le.mp hlog).1,(abs_le.mp hlog).2]
      rw [show log (index Z j)*w j-1=(log (index Z j)-r/volume (Z+j))*w j by dsimp [w]; field_simp [(volume_pos _).ne'],
        abs_mul,abs_of_pos (hw j)];exact mul_le_mul_of_nonneg_right hrel (hw j).le
    · have h : r/volume (Z+j)*w j=1 := by dsimp [w];field_simp [(volume_pos _).ne']
      rw [h,sub_self,abs_zero];exact mul_nonneg (by linarith) (hw j).le
  let P : Prices δ := {
    w := w, m := mass Z, l := price r Z,
    wpos := hw,
    wsmall := by
      have h := hlow 0
      have h4' : 4 ≤ (w 0)⁻¹ := by linarith [div_nonneg (by linarith:0 ≤ K+1) hd.le]
      simpa [one_div] using (le_inv_comm₀ (hw 0) (by norm_num : 0 < (4:ℝ))).mpr h4'
    mpos := fun j=>by unfold mass;split_ifs <;> positivity
    meshsize := fun j=>by
      unfold mass;split_ifs
      · apply (inv_le_comm₀ (by dsimp [index];positivity) hd).mpr
        exact (hZ (index Z j) (by dsimp [index];omega)).1.2
      · exact hd.le
    mesh := fun j=>by
      dsimp [w,mass,index];rw [show Z+(j+1) = Z+j+1 by omega, volume_step];ring
    perturb := fun j=>(hquant j).trans (by
      have h := hlow j
      have h' : (K+1)/δ ≤ (w j)⁻¹ := by linarith
      have h'' := (div_le_iff₀ hd).mp h'
      calc (K+1)*w j ≤ ((w j)⁻¹*δ)*w j := mul_le_mul_of_nonneg_right h'' (hw j).le
           _ = δ := by field_simp [(hw j).ne'])
    toll := ⟨K+1,by linarith,hquant⟩
  }
  exact ⟨Z,P,h4,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩

theorem wheel_bound {δ r:ℝ} (hr:0<r) (F:Profiles) (P:Prices δ) (Z:ℕ)
    (hw:P.w 0=volume Z/r) (hsand: ∀u ≥ (2:ℝ), F.lo u ≤ r ∧ r ≤ F.hi u)
    (S:Observation ℝ P) (hs: ∀ t a, S.val 0 t a = obs Z t a) :
    ∃ A ≥ (0:ℝ), ∀t ≥ (1:ℝ), ∀ a, 2 ≤ t*P.w 0 → defect P F S 0 t a ≤ A * rate (t*P.w 0) := by
  refine ⟨8*2^Z,by positivity,?_⟩
  intro t ht a h2
  let X := exp t
  have hX : 0<X := exp_pos _
  let u := t*P.w 0
  have H := abs_le.mp (discrepancy Z a X hX.le)
  have hrowlo : volume Z-obs Z t a ≤ (2:ℝ)^Z /X := (le_div_iff₀ hX).mpr (by
    change (volume Z-((rough Z a X).card:ℝ)/X)*X ≤ _;field_simp; linarith)
  have hrowhi : obs Z t a - volume Z ≤ (2:ℝ)^Z/X := (le_div_iff₀ hX).mpr (by
    change (((rough Z a X).card:ℝ)/X-volume Z)*X ≤ _;field_simp; linarith)
  have he := Real.pow_div_factorial_le_exp (t/2) (by linarith) 2
  norm_num [Nat.factorial] at he
  have hhalf : (t^2:ℝ) ≤ 8*exp (t/2) := by nlinarith
  have hrate : exp (-(t/2)) ≤ rate u := by
    unfold rate; apply exp_le_exp.mpr;apply neg_le_neg;apply max_le (by linarith)
    dsimp [u]; nlinarith [mul_le_mul_of_nonneg_left P.wsmall (by linarith: 0 ≤ t)]
  have hscale : t^2*((2:ℝ)^Z/X) ≤ (8*2^Z)*rate u := by
    calc _ ≤ (8*exp (t/2))*((2:ℝ)^Z/X) := mul_le_mul_of_nonneg_right hhalf (by positivity)
         _ = (8*2^Z)*exp (-(t/2)) := by
           dsimp [X];rw [exp_neg,show exp t = exp (t/2)*exp (t/2) by rw [←exp_add];ring_nf];field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hrate (by positivity)
  have hwh : P.w 0*r=volume Z := by rw [hw];field_simp
  have hp := hsand u h2
  unfold defect; rw [hs]
  apply max_le
  · apply le_trans _ hscale;apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hp.1 (P.wpos 0).le,hwh,hrowlo]
  · apply le_trans _ hscale;apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    linarith only [mul_le_mul_of_nonneg_left hp.2 (P.wpos 0).le,hwh,hrowhi]

end Actual25
