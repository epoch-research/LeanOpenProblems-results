import Submission.R970.Support
import Submission.R970.DensityMargin
/-! Bridge the one-sided band bound and the finite Euler sieve estimate to a
quadratic escape theorem conditional only on the displayed finite-sieve
certificate. `v,t,after,cost` are the exact numerical operations in that certificate.
-/
noncomputable section
namespace Erdos970.Density
open Finset Real Margin Support

def v : List ℕ → ℝ
  | [] => 1
  | p :: ps => (1 - 1/(p:ℝ)) * v ps

def t : List ℕ → ℝ
  | [] => 0
  | p :: ps => 1/(p:ℝ) + t ps

def after : List ℕ → ℕ → List ℕ
  | [],_ => []
  | p::ps,q => if q=p then ps else after ps q

def cost (L : List ℕ) (p : ℕ) := 1 / v (after L p)

def interval (a : ℤ) (m : ℕ) (L : List ℕ) : Finset ℤ :=
  (Ico a (a+m)).filter fun x => ∀ p ∈ L, ¬(p:ℤ)∣x

/-- Finite input available from `depthCut_interval` and `W_le_two_div`. -/
abbrev Certificate : Prop := ∀ {R : ℕ} (L : List ℕ) {S A B : ℝ}, R%2=1 → L.Nodup →
    (∀ p ∈ L, p.Prime) → 2*(1/v L) ≤ S → 0≤A → 0≤B →
    (∀ p ∈ L, log p ≤ A*cost L p+B) → ∀ (a : ℤ) (m : ℕ),
    (m:ℝ)*(v L-2/S-(t L)^(R+1)/(R+1).factorial) -
      (exp (A*(S-1)+B*R)+1) ≤ (interval a m L).card

lemma v_pos : ∀ {L}, (∀ p∈L, Nat.Prime p) → 0<v L
  | [],_ => by simp [v]
  | p::L,hP => by
    have hp : (1:ℝ)<p := by exact_mod_cast (hP p (.head _)).one_lt
    exact mul_pos (sub_pos.mpr ((div_lt_one (by linarith)).2 hp)) (v_pos (fun q hq => hP q (.tail _ hq)))

lemma t_nonneg : ∀ L, 0≤t L
  | [] => le_rfl
  | p::L => add_nonneg (by positivity) (t_nonneg L)

lemma v_le_exp : ∀ {L}, (∀ p∈L, Nat.Prime p) → v L ≤ exp (-t L)
  | [],_ => by simp [v,t]
  | p::L,hP => by
    have ht := fun q hq => hP q (.tail _ hq)
    have he := add_one_le_exp (-(1/(p:ℝ)))
    simp only [v,t,neg_add_rev,Real.exp_add]
    rw [mul_comm (exp _)]
    exact mul_le_mul (by linarith) (v_le_exp ht) (v_pos ht).le (exp_pos _).le

lemma t_le_log {L : List ℕ} (hP : ∀ p∈L,p.Prime) {x : ℝ} (hx : 0<x)
    (h : 1≤v L * x) : t L ≤ log x := by
  apply (le_log_iff_exp_le hx).mpr
  have he := mul_le_mul_of_nonneg_right (v_le_exp hP) hx.le
  rw [exp_neg, ← div_eq_inv_mul] at he
  simpa using (le_div_iff₀ (exp_pos _)).mp (h.trans he)

lemma scale_eq {L : List ℕ} (hP : ∀ p∈L,p.Prime) (ho : L.Pairwise (·>·))
    (p : ℕ) (hp : p∈L) : scale L.toFinset p = v L * cost L p := by
  induction L with
  | nil => simp at hp
  | cons q L ih =>
    obtain ⟨hL,hord⟩ := List.pairwise_cons.mp ho
    have hqL : q ∉ L := fun h => lt_irrefl q (hL _ h)
    have ht := fun u hu => hP u (.tail _ hu)
    by_cases h : p=q
    · subst p
      have hf : (L.toFinset.filter (q ≤ ·)) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro r hr; exact not_le_of_gt (hL r (by simpa using hr))
      simp [scale,cost,v,after,List.toFinset_cons,filter_insert,hf,(v_pos ht).ne']
    · have hpt : p∈L := (List.mem_cons.mp hp).resolve_left h
      have hle : p ≤ q := (hL _ hpt).le
      rw [scale,List.toFinset_cons,filter_insert,if_pos hle,
        prod_insert (show q ∉ L.toFinset.filter (p ≤ ·) by simp [hqL])]
      change (1-1/(q:ℝ))*scale L.toFinset p = _
      rw [ih ht hord hpt]
      simp [cost,after,h,v,mul_assoc]

private lemma fiber_le (a : ℤ) (m q : ℕ) (hq : 0<q) :
    (((Ico a (a+m)).filter fun n => (q:ℤ)∣n).card:ℝ) ≤ m/q+1 := by
  have hq' : 0 < (q:ℤ) := by exact_mod_cast hq
  have he := Int.Ico_filter_dvd_card a (a+m) hq'
  push_cast at he
  set A := (a:ℚ) / q
  set B := ((a:ℚ)+m) / q
  have he' : (((Ico a (a+m)).filter fun n => (q:ℤ)∣n).card : ℤ) = max (⌈B⌉-⌈A⌉) 0 := he
  have hab : A≤B := by dsimp [A,B]; gcongr; simp
  rw [max_eq_left (sub_nonneg.mpr (Int.ceil_le_ceil hab))] at he'
  have heQ : (((Ico a (a+m)).filter fun n => (q:ℤ)∣n).card : ℚ) = ⌈B⌉-⌈A⌉ := by exact_mod_cast he'
  have hQ : (((Ico a (a+m)).filter fun n => (q:ℤ)∣n).card : ℚ) ≤ m/q+1 := by
    rw [heQ]
    have hAB : B-A = m/q := by dsimp [A,B]; ring
    linarith [Int.le_ceil A, Int.ceil_lt_add_one B]
  have hR := Rat.cast_le (K:=ℝ) |>.mpr hQ
  simpa using hR

/-- Conditional on the genuine finite sieve certificate (proved in the other
modules), one-sided Mertens implies no interval of length `k^2` is covered when
the Euler density is not extremely close to minimal. -/
theorem escape_of_density (cert : Certificate) {K : ℝ} (hK : 0<K) (hband : PrimeBand K)
    {k : ℕ} (hk : 0<k) (hx : 64 ≤ log k) (P : Finset ℕ)
    (hpr : ∀ p ∈ P,p.Prime) (hcard : P.card ≤ k) (a : ℤ)
    (hden : (36*(K+3)+24) * log (log k) ≤
      v ((P.filter (·≤⌊(k:ℝ)*(log k)^4⌋₊)).sort (·≥·)) * log k) :
    ∃ i < k^2, ∀ p∈P, ¬(p:ℤ) ∣ a + (i:ℕ) := by
  let x := log (k:ℝ)
  have hx' : 64≤x := hx
  have hxp : 0<x := by linarith
  have hxl : 1≤log x := (le_log_iff_exp_le hxp).mpr (by linarith [exp_one_lt_d9])
  have hk' : (0:ℝ)<k := by exact_mod_cast hk
  let z := ⌊(k:ℝ)*x^4⌋₊
  let P₀ := P.filter (·≤z)
  let L := P₀.sort (·≥·)
  have hmem {q : ℕ} : q∈L ↔ q∈P₀ := Finset.mem_sort ..
  have hmem' {q : ℕ} : q∈L ↔ q∈P ∧ q≤z := by rw [hmem]; simp [P₀]
  have hLP : ∀ p∈L,p.Prime := fun p h => hpr p (hmem'.mp h).1
  have hond : L.Nodup := sort_nodup ..
  have hos : L.Pairwise (·>·) := (sortedGT_sort P₀).pairwise
  have hPL : L.toFinset=P₀ := by ext q; simpa only [List.mem_toFinset] using (hmem (q:=q))
  have hV := v_pos hLP
  have hB : (0:ℝ)≤K+3 := by linarith
  have hd : (36*(K+3)+24) * log x ≤ v L * x := hden
  have hVs : 1≤v L*x := by nlinarith [mul_nonneg hB (show 0≤log x by linarith)]
  have hτ := t_le_log hLP hxp hVs
  have he : exp x = k := Real.exp_log hk'
  have he2 : exp (2*x) = (k:ℝ)^2 := by rw [two_mul,exp_add,he]; ring
  have hz2 : 2 ≤ z := by
    apply Nat.le_floor
    change (2:ℝ) ≤ (k:ℝ) * x^4
    have hh : x^4≥2 := by nlinarith [sq_nonneg (x*x-2),sq_nonneg (x-2)]
    have : (1:ℝ)≤k := by exact_mod_cast hk
    nlinarith [mul_nonneg (sub_nonneg.mpr this) (pow_nonneg hxp.le 4)]
  have hzU : log z ≤ U x := by
    have hl := log_le_log (show (0:ℝ)<z by exact_mod_cast (by omega : 0<z)) (Nat.floor_le (show 0≤(k:ℝ)*x^4 by positivity))
    rw [log_mul hk'.ne' (pow_pos hxp 4).ne',log_pow] at hl
    dsimp [U,x] at *; linarith only [hl,hxl]
  have hc : ∀ p∈L, log p ≤ (U x * v L)*cost L p + (K+3) := by
    intro p hp
    have hP₀ : ∀q∈L.toFinset,q.Prime ∧ q≤z := fun q h => by
      have hq : q∈L := by simpa using h
      exact ⟨hLP q hq,(hmem'.mp hq).2⟩
    have hh := log_le_scale_mul_add hband hP₀ (hLP p hp).two_le (hmem'.mp hp).2
    have hm := mul_le_mul_of_nonneg_left hzU (scale_pos (fun q h => (hP₀ q h).1.two_le) p).le
    rw [scale_eq hLP hos p hp] at hh hm
    linarith
  have hcert := cert L (R_odd x) hond hLP (S_ge hx' hV) (mul_nonneg (U_pos hx').le hV.le) hB hc a (k^2)
  have hmarg := density_margin hx' hV hB hd (t_nonneg L) hτ
  rw [he,he2] at hmarg
  push_cast at hcert
  have hs : (k:ℝ)^2/x^4 + (k:ℝ) < (interval a (k^2) L).card := hmarg.trans_le hcert
  let T := P \ P₀
  let F (q : ℕ) := (Ico a (a+(k^2:ℕ))).filter fun n => (q:ℤ)∣n
  have hf (q : ℕ) (hq : q∈T) : ((F q).card:ℝ) ≤ (k:ℝ)/x^4+1 := by
    obtain ⟨hq,hout⟩ := mem_sdiff.mp hq
    have hqz : z<q := by by_contra! hh; exact hout (mem_filter.mpr ⟨hq,hh⟩)
    have hqz' : (k:ℝ)*x^4 < q := Nat.lt_of_floor_lt hqz
    have h := fiber_le a (k^2) q (hpr q hq).pos
    change _ ≤ _ at h
    push_cast at h
    refine h.trans (add_le_add_left ?_ 1)
    rw [div_le_div_iff₀ (by exact_mod_cast (hpr q hq).pos) (pow_pos hxp _)]
    nlinarith [mul_le_mul_of_nonneg_left hqz'.le hk'.le]
  have htc : (T.card:ℝ) ≤ k := by exact_mod_cast (card_le_card sdiff_subset).trans hcard
  have hT : ((T.biUnion F).card:ℝ) ≤ (k:ℝ)^2/x^4 + k := by
    calc
      _ ≤ ∑ q ∈ T, ((F q).card:ℝ) := by exact_mod_cast (card_biUnion_le (s:=T) (t:=F))
      _ ≤ ∑ _q ∈ T, ((k:ℝ)/x^4+1) := sum_le_sum hf
      _ = (T.card:ℝ)*((k:ℝ)/x^4+1) := by simp; ring
      _ ≤ (k:ℝ)*((k:ℝ)/x^4+1) := mul_le_mul_of_nonneg_right htc (by positivity)
      _ = _ := by ring
  have hnsub : ¬ interval a (k^2) L ⊆ T.biUnion F := fun h => (hs.trans_le (by exact_mod_cast card_le_card h)).not_ge hT
  obtain ⟨n,hn,hh⟩ := Set.not_subset.mp hnsub
  obtain ⟨hnab,hgood⟩ := mem_filter.mp hn
  obtain ⟨hl,hu⟩ := mem_Ico.mp hnab
  have hcast : ((n-a).toNat:ℤ)=n-a := Int.toNat_of_nonneg (by linarith)
  refine ⟨(n-a).toNat, ?_, fun p hp hdiv => ?_⟩
  · zify
    change n < a + (↑(k^2:ℕ):ℤ) at hu
    push_cast at hu
    omega
  · have haveeq : a + ((n-a).toNat:ℤ)=n := by omega
    rw [haveeq] at hdiv
    by_cases hpl : p∈L
    · exact hgood p hpl hdiv
    · exact hh (mem_biUnion.mpr ⟨p,mem_sdiff.mpr ⟨hp,fun h => hpl (hmem.mpr h)⟩,mem_filter.mpr ⟨hnab,hdiv⟩⟩)

end Erdos970.Density
end
