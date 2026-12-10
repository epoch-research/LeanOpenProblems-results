import Submission.E773.Base
/-!
# Exceptional physical gaps for the primitive trade charts

The physical gap energy is normalized only by `N`, not its square.
A nonzero signed product `θ*a*b*c=h` has at most `4*τ(|h|)^2`
possible triples, since the first two signed factors determine the third. A
free coordinate (e.g. the first endpoint of a difference `m-l`) costs exactly
the number of permitted values of that coordinate, independent of `h`.
-/
noncomputable section
namespace E773.GapEnergy
open Finset Filter

/-- Energy of the untruncated root derivative at signed gap `h`. -/
def E (Y : ℕ) (w : Wave) (h : ℤ) : ℝ :=
  (∑ z ∈ rootBox Y, ‖w (z+h)‖^2 * ‖w z‖^2) / (rootN Y : ℝ)

lemma E_nonneg (Y : ℕ) (w : Wave) (h : ℤ) : 0 ≤ E Y w h := by unfold E; positivity

lemma E_eq_massSq (Y : ℕ) (w : Wave) (h : ℤ) :
    E Y w h = massSq Y (fun z => w (z+h) * star (w z)) := by
  simp [E,massSq,mul_pow]

private theorem shifted_sq_le {Y : ℕ} {w : Wave} (hs : Supported Y w) (S : Finset ℤ) (z : ℤ) :
    ∑ h ∈ S, ‖w (z+h)‖^2 ≤ ∑ x ∈ rootBox Y, ‖w x‖^2 := by
  let F := fun x : ℤ => ‖w x‖^2
  let T := S.image (z+·)
  have h : ∑ h ∈ S, F (z+h) = ∑ t ∈ T, F t := Eq.symm (sum_image (fun _ _ _ _ e => add_left_cancel e))
  have e : ∑ t ∈ T, F t = ∑ t ∈ T ∩ rootBox Y, F t := by
    symm; apply sum_subset inter_subset_left
    intro i hi hi'
    have hno : i ∉ rootBox Y := fun hr => hi' (mem_inter.mpr ⟨hi,hr⟩)
    simp [F,hs i hno]
  exact h.le.trans (e.le.trans (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => sq_nonneg _)))

/-- Uniform over all finite sets of queried gaps, with no bound on the gaps. -/
theorem sum_E_le {Y : ℕ} {w : Wave} (hs : Supported Y w) (S : Finset ℤ) :
    ∑ h ∈ S, E Y w h ≤ (rootN Y : ℝ)*(massSq Y w)^2 := by
  let N : ℝ := rootN Y
  let J := ∑ x ∈ rootBox Y, ‖w x‖^2
  have h0 : 0≤N := Nat.cast_nonneg _
  by_cases hn : N=0
  · simp [E,massSq,show (rootN Y:ℝ)=0 from hn]
  have hpos : 0<N := lt_of_le_of_ne h0 (Ne.symm hn)
  have zsum : ∑ h ∈ S, (∑ z ∈ rootBox Y, ‖w (z+h)‖^2 * ‖w z‖^2) ≤ J^2 := by
    rw [sum_comm]; simp_rw [←sum_mul]
    calc ∑ z ∈ rootBox Y, (∑ h ∈ S, ‖w (z+h)‖^2)*‖w z‖^2
        ≤ ∑ z ∈ rootBox Y, J*‖w z‖^2 := sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (shifted_sq_le hs S i) (sq_nonneg _))
      _ = J^2 := by rw [←mul_sum,pow_two]
  simp only [E, ←sum_div]
  calc _ ≤ J^2/N := (div_le_div_iff_of_pos_right hpos).mpr zsum
       _ = _ := by change J^2/N=N*(J/N)^2; field_simp

/-- Nonzero-energy gaps really are differences of two roots in the support box. -/
theorem natAbs_le_of_E_pos {Y : ℕ} {w : Wave} (hs : Supported Y w) {h : ℤ}
    (he : 0<E Y w h) : h.natAbs ≤ 2*rootN Y := by
  by_contra! hh
  have val (z : ℤ) (hz : z ∈ rootBox Y) : w (z+h) = 0 := by
    apply hs
    intro hr
    have bz := mem_Icc.mp (mem_of_mem_erase hz : z ∈ intBox (rootN Y))
    have br := mem_Icc.mp (mem_of_mem_erase hr : z+h ∈ intBox (rootN Y))
    omega
  have : E Y w h=0 := by unfold E; rw [sum_eq_zero fun z hz => by rw [val z hz]; simp, zero_div]
  linarith

private def sd (h : ℤ) := (h.natAbs.divisors.image (fun n : ℕ => (n:ℤ))) ∪
  (h.natAbs.divisors.image (fun n : ℕ => -(n:ℤ)))
private theorem in_sd {a h : ℤ} (hh : h ≠ 0) (hd : a ∣ h) : a∈sd h := by
  have H : a.natAbs ∈ h.natAbs.divisors := Nat.mem_divisors.mpr ⟨Int.natAbs_dvd_natAbs.mpr hd,by simpa using hh⟩
  rcases le_or_gt 0 a with ha|ha
  · exact mem_union_left _ (mem_image.mpr ⟨_,H,Int.natAbs_of_nonneg ha⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨_,H,by rw [Int.natCast_natAbs,abs_of_neg ha,neg_neg]⟩)
private theorem sd_card (h : ℤ) : (sd h).card ≤ 2*h.natAbs.divisors.card := by
  exact (card_union_le ..).trans <| (Nat.add_le_add card_image_le card_image_le).trans_eq (two_mul _).symm

/-- Any finite family indexed without repetitions by signed factors and a free
coordinate. Applies at any signed common scalar `θ`, not only `2`. -/
theorem card_product_fiber {ι κ : Type*} (P : Finset ι) (C : Finset κ)
    (t : ι → κ) (a b c : ι → ℤ) (θ h : ℤ) (hh : h≠0)
    (hm : ∀ i∈P, t i ∈ C)
    (hinj : ∀ i∈P, ∀ j∈P, t i=t j → a i=a j → b i=b j → c i=c j → i=j) :
    (P.filter (fun i => θ*a i*b i*c i=h)).card ≤ C.card * (4*h.natAbs.divisors.card^2) := by
  classical
  let F := P.filter (fun i => θ*a i*b i*c i=h)
  have inj : Set.InjOn (fun i => (t i,a i,b i)) F := by
    intro i hi j hj ij
    obtain ⟨hi,ei⟩ := mem_filter.mp hi; obtain ⟨hj,ej⟩ := mem_filter.mp hj
    change (t i,a i,b i)=(t j,a j,b j) at ij
    simp only [Prod.mk.injEq] at ij; obtain ⟨ht,ha,hb⟩ := ij
    apply hinj _ hi _ hj ht ha hb
    have ne : θ*a j*b j≠0 := by intro hz; rw [hz,zero_mul] at ej; exact hh ej.symm
    apply mul_left_cancel₀ ne; simpa only [←ha,←hb] using ei.trans ej.symm
  have maps : Set.MapsTo (fun i => (t i,a i,b i)) F (C ×ˢ (sd h ×ˢ sd h) : Finset _) := by
    intro i hi; obtain ⟨hi,ei⟩ := mem_filter.mp hi
    apply mk_mem_product (hm i hi)
    apply mk_mem_product <;> apply in_sd hh
    · exact ⟨θ*b i*c i, by rw [←ei]; ring⟩
    · exact ⟨θ*a i*c i, by rw [←ei]; ring⟩
  apply (card_le_card_of_injOn _ maps inj).trans
  rw [card_product,card_product]
  calc C.card*((sd h).card*(sd h).card) ≤ C.card*((2*h.natAbs.divisors.card)*(2*h.natAbs.divisors.card)) := by gcongr <;> exact sd_card h
       _ = _ := by ring

/-- The finite Markov argument for any list of *bad* labels, priced by its
largest normalized physical-gap multiplicity. Extra pruning costs nothing. -/
theorem bad_card_of_mult {ι : Type*} {Y : ℕ} {w : Wave} (hs : Supported Y w)
    (P : Finset ι) (g : ι→ℤ) {K M : ℝ} (hM : 0≤M)
    (hbad : ∀ i∈P, K ≤ E Y w (g i))
    (hh : ∀ h∈P.image g, ((P.filter (fun i => g i=h)).card : ℝ) ≤ M) :
    (P.card:ℝ)*K ≤ M*((rootN Y:ℝ)*(massSq Y w)^2) := by
  classical
  let T := P.image g
  have e : ∑ i∈P, E Y w (g i) = ∑ h∈T, (P.filter (fun i => g i=h)).card * E Y w h := by
    rw [←sum_fiberwise_of_maps_to (fun i h ↦ mem_image_of_mem g h : ∀ i∈P, g i∈T) (fun i => E Y w (g i))]
    refine sum_congr rfl fun h _ => ?_
    simp_rw [←nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun i hi => congrArg _ (mem_filter.mp hi).2
  calc (P.card:ℝ)*K = ∑ _ ∈ P, K := by simp
       _ ≤ ∑ i∈P, E Y w (g i) := sum_le_sum hbad
       _ = _ := e
       _ ≤ ∑ h∈T, M*E Y w h := sum_le_sum fun h ht => mul_le_mul_of_nonneg_right (hh h ht) (E_nonneg ..)
       _ ≤ _ := by rw [←mul_sum]; exact mul_le_mul_of_nonneg_left (sum_E_le hs T) hM

-- Elementary uniform divisor bound; this local version is independently packaged
-- to avoid an import-order constraint on the chart pair marginal.
private theorem tau_le_rpow (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ)^e := by
  classical
  obtain ⟨K, hK⟩ := exists_nat_gt ((2 : ℝ)^e⁻¹)
  let d : ℝ := min 1 ((2 : ℝ)^e - 1)
  have hd : 0<d := lt_min zero_lt_one (sub_pos.mpr (Real.one_lt_rpow (by norm_num) he))
  have hd1 : d≤1 := min_le_left _ _
  let w (p : ℕ) : ℝ := if p ∈ range K then d⁻¹ else 1
  have local_bound (p k : ℕ) (hp : p.Prime) : (k : ℝ)+1 ≤ w p * ((p : ℝ)^e)^k := by
    by_cases h : p ∈ range K
    · have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
      have hdsub : d ≤ (p : ℝ)^e - 1 := (min_le_right _ _).trans
        (sub_le_sub_right (Real.rpow_le_rpow (by norm_num) hp2 he.le) _)
      have hbern := one_add_mul_sub_le_pow
        (show -(1 : ℝ) ≤ (p : ℝ)^e by linarith [Real.rpow_nonneg (Nat.cast_nonneg p) e]) k
      simp only [w, if_pos h]; rw [←div_eq_inv_mul,le_div_iff₀ hd]
      calc ((k:ℝ)+1)*d = (k:ℝ)*d + d := by ring
           _ ≤ k*((p:ℝ)^e-1)+1 := add_le_add (mul_le_mul_of_nonneg_left hdsub (Nat.cast_nonneg k)) hd1
           _ ≤ _ := by linarith only [hbern]
    · have hKp : K ≤ p := Nat.le_of_not_gt (fun hlt ↦ h (mem_range.mpr hlt))
      have hpbig : 2 ≤ (p : ℝ)^e := (Real.rpow_inv_le_iff_of_pos (by norm_num) (Nat.cast_nonneg p) he).mp
        (hK.le.trans (Nat.cast_le.mpr hKp))
      simp only [w, if_neg h, one_mul]
      calc (k:ℝ)+1 ≤ (2:ℝ)^k := by exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self : k<2^k)
           _ ≤ _ := pow_le_pow_left₀ (by norm_num) hpbig k
  refine ⟨d⁻¹ ^ K, pow_pos (inv_pos.mpr hd) _, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow he.ne']
  have hw : (∏ p ∈ n.primeFactors, w p) ≤ d⁻¹ ^ K := by
    simp only [w, prod_ite_mem, prod_const]
    apply pow_le_pow_right₀ ((one_le_inv₀ hd).mpr hd1)
    exact (card_le_card inter_subset_right).trans_eq (card_range _)
  have hprod : (∏ p ∈ n.primeFactors, ((p:ℝ)^e)^n.factorization p) = (n:ℝ)^e := by
    calc _ = ∏ p ∈ n.primeFactors, ((p:ℝ)^n.factorization p)^e :=
           prod_congr rfl fun p _ ↦ Real.rpow_pow_comm (Nat.cast_nonneg p) _ _
         _ = (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p)^e := Real.finsetProd_rpow _ _ (fun _ _ ↦ by positivity) _
         _ = _ := congrArg (fun x : ℝ => x^e) (by exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm)
  calc (n.divisors.card:ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p:ℝ)+1) := by simp [Nat.card_divisors hn]
       _ ≤ ∏ p ∈ n.primeFactors, w p * ((p:ℝ)^e)^n.factorization p :=
         prod_le_prod (fun _ _ ↦ by positivity) (fun p hp ↦ local_bound p _ (Nat.prime_of_mem_primeFactors hp))
       _ = (∏ p ∈ n.primeFactors, w p)*(n:ℝ)^e := by rw [prod_mul_distrib,hprod]
       _ ≤ _ := mul_le_mul_of_nonneg_right hw (Real.rpow_nonneg (Nat.cast_nonneg _) _)

/-- A cutoff uniform in every physical gap and in the functions to be tested. -/
theorem eventual_tau (e : ℝ) (he : 0<e) : ∀ᶠ Y : ℕ in atTop,
    ∀ n : ℕ, n≤2*rootN Y → 4*(n.divisors.card:ℝ)^2 ≤ (Y:ℝ)^e := by
  let η := e/400
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨C,hC,hτ⟩ := tau_le_rpow η hη
  have ht := (tendsto_rpow_atTop (half_pos he)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1:ℕ),ht.eventually_ge_atTop (4*(C*(2:ℝ)^η)^2)] with Y hY hm n hn
  have hY0 : 0 < (Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  have hpow : ((rootN Y:ℕ):ℝ)^η = (Y:ℝ)^(e/4) := by
    simp only [rootN,Nat.cast_pow]; rw [←Real.rpow_natCast (Y:ℝ) 100,←Real.rpow_mul hY0.le]
    congr 1; dsimp [η]; ring
  have h : (n.divisors.card:ℝ) ≤ (C*2^η)*(Y:ℝ)^(e/4) := by
    apply (hτ n).trans
    have c := Real.rpow_le_rpow (Nat.cast_nonneg n) (show (n:ℝ)≤2*rootN Y by exact_mod_cast hn) hη.le
    rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _),hpow] at c
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left c hC.le
  change 4*(C*(2:ℝ)^η)^2 ≤ (Y:ℝ)^(e/2) at hm
  calc 4*(n.divisors.card:ℝ)^2 ≤ 4*((C*2^η)*(Y:ℝ)^(e/4))^2 := by gcongr
       _ = (4*(C*2^η)^2)*(Y:ℝ)^(e/2) := by rw [mul_pow,←mul_assoc,←Real.rpow_mul_natCast hY0.le]; congr 2; norm_num; ring
       _ ≤ (Y:ℝ)^(e/2)*(Y:ℝ)^(e/2) := mul_le_mul_of_nonneg_right hm (Real.rpow_nonneg hY0.le _)
       _ = _ := by rw [←Real.rpow_add hY0]; congr 1; ring

/-- High-energy counting for nonzero physical products. The cutoff on `Y` in
`eventual_tau` is independent of the host and all chart data. -/
theorem product_bad {ι κ : Type*} {Y : ℕ} {w : Wave} (hs : Supported Y w)
    (P : Finset ι) (C : Finset κ) (t : ι → κ) (a b c : ι → ℤ) (θ : ℤ)
    (hm : ∀ i∈P, t i∈C)
    (hinj : ∀ i∈P, ∀ j∈P, t i=t j → a i=a j → b i=b j → c i=c j → i=j)
    {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ n : ℕ, n≤2*rootN Y → 4*(n.divisors.card:ℝ)^2 ≤ B)
    {K : ℝ} (hK : 0<K) (hn : ∀ i∈P, θ*a i*b i*c i ≠ 0)
    (hb : ∀ i∈P, K ≤ E Y w (θ*a i*b i*c i)) :
    (P.card:ℝ)*K ≤ (C.card:ℝ)*B*((rootN Y:ℝ)*(massSq Y w)^2) := by
  classical
  apply bad_card_of_mult hs P (fun i => θ*a i*b i*c i) (mul_nonneg (Nat.cast_nonneg _) hB) hb
  intro h hmem
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hmem
  have ht := hτ _ (natAbs_le_of_E_pos hs (hK.trans_le (hb i hi)))
  have hmul := card_product_fiber P C t a b c θ _ (hn i hi) hm hinj
  exact (show (((P.filter _).card:ℕ):ℝ) ≤ (C.card:ℝ)*(4*((θ*a i*b i*c i).natAbs.divisors.card:ℝ)^2) by exact_mod_cast hmul).trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _))

abbrev Triple := ℕ × ℕ × ℤ
abbrev Quad := (ℕ × ℕ) × ℕ × ℤ
/-- The common scalar is usually `2` or `-2`. -/
def gap3 (θ : ℤ) (t : Triple) : ℤ := θ*t.1*t.2.1*t.2.2
/-- Two points in one `(n,d)` row share their factor `θ*n*d`. -/
def gap4 (θ : ℤ) (t : Quad) : ℤ := θ*((t.1.1:ℤ)-(t.1.2:ℤ))*t.2.1*t.2.2

/-- Nonzero gaps with large derivative energy can be removed globally, before
selection of a dyadic shell or an angular table. -/
theorem triples {Y : ℕ} {w : Wave} (hs : Supported Y w) (P : Finset Triple) (θ : ℤ)
    {B : ℝ} (hB : 0 ≤ B) (hτ : ∀ n : ℕ, n≤2*rootN Y → 4*(n.divisors.card:ℝ)^2 ≤ B)
    {K : ℝ} (hK : 0<K) :
    (((P.filter (fun z => gap3 θ z ≠ 0 ∧ K ≤ E Y w (gap3 θ z))).card:ℕ):ℝ)*K
      ≤ B*((rootN Y:ℝ)*(massSq Y w)^2) := by
  classical
  let T := P.filter (fun z => gap3 θ z ≠ 0 ∧ K ≤ E Y w (gap3 θ z))
  have hh := product_bad hs T ({0}:Finset ℕ) (fun _ => 0) (fun z => (z.1:ℤ)) (fun z => (z.2.1:ℤ)) (fun z => z.2.2) θ
  specialize hh (fun _ _ => mem_singleton_self _) (fun i _ j _ _ h1 h2 h3 => Prod.ext (by exact_mod_cast h1) (Prod.ext (by exact_mod_cast h2) h3))
    hB hτ hK (fun i hi => (mem_filter.mp hi).2.1) (fun i hi => (mem_filter.mp hi).2.2)
  simpa only [card_singleton,Nat.cast_one,one_mul,T] using hh

/-- The analogous price when the visible index is a *difference* of two primes
or in fact any two natural numbers, with first index in an arbitrary fixed `M`. -/
theorem pairs {Y : ℕ} {w : Wave} (hs : Supported Y w) (P : Finset Quad) (M : Finset ℕ)
    (hM : ∀ z∈P, z.1.1∈M) (θ : ℤ) {B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ n : ℕ, n≤2*rootN Y → 4*(n.divisors.card:ℝ)^2 ≤ B)
    {K : ℝ} (hK : 0<K) :
    (((P.filter (fun z => gap4 θ z ≠ 0 ∧ K ≤ E Y w (gap4 θ z))).card:ℕ):ℝ)*K
      ≤ (M.card:ℝ)*B*((rootN Y:ℝ)*(massSq Y w)^2) := by
  classical
  let T := P.filter (fun z => gap4 θ z ≠ 0 ∧ K ≤ E Y w (gap4 θ z))
  have hh := product_bad hs T M (fun z => z.1.1) (fun z => (z.1.1:ℤ)-(z.1.2:ℤ))
    (fun z => (z.2.1:ℤ)) (fun z => z.2.2) θ
  apply hh (fun z hz => hM z (mem_filter.mp hz).1) _ hB hτ hK (fun i hi => (mem_filter.mp hi).2.1) (fun i hi => (mem_filter.mp hi).2.2)
  intro i _ j _ hm hl hn hd
  apply Prod.ext (Prod.ext hm (by omega)) (Prod.ext (by exact_mod_cast hn) hd)
end E773.GapEnergy
#print axioms E773.GapEnergy.sum_E_le
#print axioms E773.GapEnergy.eventual_tau
#print axioms E773.GapEnergy.triples
#print axioms E773.GapEnergy.pairs
