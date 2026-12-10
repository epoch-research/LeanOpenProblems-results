import Submission.Proof.Costed21

/-! # Interval and bounded-weight specializations of costed panel concentration. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true


set_option maxHeartbeats 1200000
noncomputable section
open Finset
open scoped Classical BigOperators
namespace Erdos970.Panel21

lemma fits_mono {bs : List Bin} {S T : Finset ℕ} {y : ℝ} (hs : T⊆S) (h : Fits bs S y) : Fits bs T y := by
  induction bs generalizing S T y with
  | nil => exact le_trans (Nat.cast_le.mpr (card_le_card hs)) h
  | cons b bs ih => exact ⟨ih hs h.1, fun q a => ih (filter_subset_filter _ hs) (h.2 q a)⟩

lemma ap_count {S : Finset ℕ} {d N : ℕ} (hN : S⊆range N)
    (h : ∀ i∈S, ∀ j∈S, i ≡ j [MOD d]) : (S.card:ℝ) ≤ 1+N/(d:ℝ) := by
  have hf : S.card ≤ (range (N/d+1)).card := by
    refine card_le_card_of_injOn (fun j => j/d) ?_ ?_
    · intro i hi; exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp (hN hi)).le))
    · intro i hi j hj hij; change i/d=j/d at hij
      have hm : i%d=j%d := h i hi j hj
      rw [←Nat.mod_add_div i d, ←Nat.mod_add_div j d, hm, hij]
  rw [card_range] at hf
  have h' : (S.card:ℝ) ≤ ↑(N/d)+(1:ℝ) := by exact_mod_cast hf
  exact h'.trans (by linarith [Nat.cast_div_le (α:=ℝ) (m:=N) (n:=d)])

/-- Different panels use relatively prime moduli. -/
def Separated (bs : List Bin) : Prop :=
  bs.Pairwise fun b c => ∀ q r, (b.p q).Coprime (c.p r)

lemma ap_fits {bs : List Bin} {S : Finset ℕ} {d N : ℕ} (hN : S⊆range N)
    (h : ∀ i∈S, ∀ j∈S, i ≡ j [MOD d]) (hsep : Separated bs)
    (hcop : ∀ b∈bs, ∀ q, d.Coprime (b.p q)) : Fits bs S (N/(d:ℝ)) := by
  induction bs generalizing d S with
  | nil => exact ap_count hN h
  | cons b bs ih =>
    obtain ⟨hc,ht⟩ := List.pairwise_cons.mp hsep
    refine ⟨ih hN h ht (fun c hb => hcop c (List.mem_cons_of_mem _ hb)), fun q a => ?_⟩
    rw [div_div, ← Nat.cast_mul]
    have hm := hcop b (List.mem_cons_self ..) q
    refine ih (Subset.trans (filter_subset _ _) hN) ?_ ht ?_
    · intro i hi j hj
      obtain ⟨hi,h1⟩ := mem_filter.mp hi
      obtain ⟨hj,h2⟩ := mem_filter.mp hj
      exact (Nat.modEq_and_modEq_iff_modEq_mul hm).mp ⟨h i hi j hj,h1.trans h2.symm⟩
    · intro c hc' r; exact (hcop c (List.mem_cons_of_mem _ hc') r).mul_left (hc c hc' q r)

lemma interval_fits {bs : List Bin} {S : Finset ℕ} {N : ℕ} (hN : S⊆range N) (hsep : Separated bs) :
    Fits bs S N := by
  simpa using ap_fits (d:=1) hN (fun _ _ _ _ => Nat.modEq_one) hsep (by simp)

/-- Complete phase concentration on an ACTUAL interval, with arbitrary core
mask `S`. The nominal cost is multiplicative in the `h`'s, not exponential
in the number of cells of any panel. -/
theorem on_interval {bs : List Bin} {S : Finset ℕ} {N : ℕ} {K D : ℝ} (hN : S⊆range N)
    (hsep : Separated bs) (hD : 1≤D) (h : Allowed K bs)
    (hsize : 16*D^3*((4*D)^bs.length)^2 ≤ K) (hr : K ≤ N*price bs) :
    Pr (fun z => width bs D N < |drift bs S z|) ≤ families bs * Real.exp (-D) :=
  concentration hD (Nat.cast_nonneg _) (interval_fits hN hsep) h hsize hr

/-- Compress all real weights by their finitely many level sets (no Fourier
or stochastic independence in the sites is needed). -/
lemma levels {S : Finset ℕ} (u f : ℕ→ℝ) {A B : ℝ} (hA : 0≤A) (hB : 0≤B)
    (hu : ∀ j∈S, 0≤u j ∧ u j≤B)
    (hh : ∀ j∈S, |∑ i∈S.filter (fun i => u j ≤ u i), f i| ≤ A) :
    |∑ i∈S, u i*f i| ≤ B*A := by
  induction S using Finset.strongInductionOn generalizing u B with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simpa using mul_nonneg hB hA
    obtain ⟨j,hj,hmin⟩ := exists_min_image S u hS
    let T := S.filter fun i => u j < u i
    have hT : T ⊂ S := filter_ssubset.mpr ⟨j,hj,lt_irrefl _⟩
    have heq (k) (hk : k∈T) : T.filter (fun i => u k-u j ≤ u i-u j) = S.filter (fun i => u k ≤ u i) := by
      ext i; simp only [T,mem_filter,sub_le_sub_iff_right]; have hkj := (mem_filter.mp hk).2; exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,hkj.trans_le h.2⟩,h.2⟩⟩
    have ht := ih T hT (fun i => u i-u j) (B:=B-u j) (sub_nonneg.mpr (hu j hj).2)
      (fun k hk => ⟨(sub_nonneg.mpr (mem_filter.mp hk).2.le), sub_le_sub_right (hu k (mem_filter.mp hk).1).2 _⟩)
      (fun k hk => by rw [heq k hk]; exact hh k (mem_filter.mp hk).1)
    have hsplit : ∑ i∈S, u i*f i = u j*(∑ i∈S, f i) + ∑ i∈T, (u i-u j)*f i := by
      dsimp only [T]; rw [mul_sum, sum_filter, ← sum_add_distrib]; apply sum_congr rfl; intro i hi
      split_ifs with hh'
      · ring
      · rw [le_antisymm (le_of_not_gt hh') (hmin i hi)]; ring
    rw [hsplit]; refine (abs_add_le ..).trans ?_; rw [abs_mul,abs_of_nonneg (hu j hj).1]
    have hsum : |∑ i∈S, f i| ≤ A := by
      have he : S.filter (fun i => u j ≤ u i) = S := filter_eq_self.mpr hmin
      simpa [he] using hh j hj
    linarith [mul_le_mul_of_nonneg_left hsum (hu j hj).1]


def centered (bs : List Bin) (z : Env bs) (i : ℕ) : ℝ := mult bs z i - intensity bs

def stat (bs : List Bin) (S : Finset ℕ) (u : ℕ→ℝ) (z : Env bs) : ℝ := ∑ i∈S, u i * centered bs z i

lemma drift_eq (bs : List Bin) (S : Finset ℕ) (z : Env bs) : drift bs S z = ∑ i∈S, centered bs z i := by
  simp [centered,drift,row,sum_sub_distrib,nsmul_eq_mul]

lemma width_nonneg {bs : List Bin} {K D y : ℝ} (hy : 0≤y) (hD : 0≤D) (h : Allowed K bs) : 0≤width bs D y := by
  have := (price_pos h).le; unfold width; positivity

lemma weighted_nonneg {bs : List Bin} {S : Finset ℕ} {K D y B : ℝ} (u : ℕ→ℝ) (hB : 0≤B)
    (hu : ∀ j∈S, 0≤u j ∧ u j≤B) (hD : 1≤D) (hy : 0≤y) (hfit : Fits bs S y)
    (h : Allowed K bs) (hsize : 16*D^3*((4*D)^bs.length)^2 ≤ K) (hr : K ≤ y*price bs) :
    Pr (fun z => B*width bs D y < |stat bs S u z|) ≤ S.card* (families bs*Real.exp (-D)) := by
  let R (j : S) := S.filter fun i => u j ≤ u i
  have hbad (j : S) : Pr (fun z => width bs D y < |drift bs (R j) z|) ≤ families bs*Real.exp (-D) :=
    concentration hD hy (fits_mono (filter_subset _ _) hfit) h hsize hr
  have hwidth := width_nonneg hy (show 0≤D by linarith) h
  calc
    _ ≤ Pr (fun z => ∃ j : S, width bs D y < |drift bs (R j) z|) := by
      refine Pr_mono (fun z hz => ?_); by_contra! hn
      exact hz.not_ge (levels u _ hwidth hB hu fun j hj => by simpa only [drift_eq,R] using hn ⟨j,hj⟩)
    _ ≤ _ := (Pr_exists _).trans (by grw [sum_le_sum (fun j _ => hbad j)]; simp)

/-- Bounded signed core weights and unbalanced panels are both allowed; the
center is their own correct product mean (`stat` subtracts `intensity bs`). -/
theorem weighted {bs : List Bin} {S : Finset ℕ} {K D y B : ℝ} (u : ℕ→ℝ) (hB : 0≤B)
    (hu : ∀ j∈S, |u j|≤B) (hD : 1≤D) (hy : 0≤y) (hfit : Fits bs S y)
    (h : Allowed K bs) (hsize : 16*D^3*((4*D)^bs.length)^2 ≤ K) (hr : K ≤ y*price bs) :
    Pr (fun z => 2*B*width bs D y < |stat bs S u z|) ≤ 2*S.card*(families bs*Real.exp (-D)) := by
  let u₁ := fun j => max (u j) 0
  let u₂ := fun j => max (-u j) 0
  have h₁ := weighted_nonneg u₁ hB (fun j hj => ⟨le_max_right .., max_le ((le_abs_self _).trans (hu j hj)) hB⟩) hD hy hfit h hsize hr
  have h₂ := weighted_nonneg u₂ hB (fun j hj => ⟨le_max_right .., max_le ((neg_le_abs _).trans (hu j hj)) hB⟩) hD hy hfit h hsize hr
  have hdiff (z : Env bs) : stat bs S u z = stat bs S u₁ z - stat bs S u₂ z := by
    simp only [stat,←sum_sub_distrib,←sub_mul]; apply sum_congr rfl; intro j _
    dsimp [u₁,u₂]; rcases le_total (u j) 0 with hj | hj
    · rw [max_eq_right hj,max_eq_left (neg_nonneg.mpr hj),zero_sub,neg_neg]
    · rw [max_eq_left hj,max_eq_right (neg_nonpos.mpr hj),sub_zero]
  refine (Pr_mono (fun z hz => ?_)).trans ((Pr_or _ _).trans (le_trans (add_le_add h₁ h₂) (by ring_nf; rfl)))
  by_contra! hn
  have hh := abs_sub_le (stat bs S u₁ z) 0 (stat bs S u₂ z); rw [sub_zero,zero_sub,abs_neg] at hh
  rw [hdiff] at hz; linarith [hn.1, hn.2]

lemma intensity_nonneg (bs : List Bin) : 0 ≤ intensity bs := by
  induction bs with
  | nil => exact zero_le_one
  | cons b bs ih => exact mul_nonneg b.s_nonneg ih

lemma intensity_le_one {K : ℝ} {bs : List Bin} (h : Allowed K bs) : intensity bs ≤ 1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    exact mul_le_one₀ ((h b (List.mem_cons_self ..)).2.2.1.trans (h b (List.mem_cons_self ..)).2.1)
      (intensity_nonneg bs) (ih (allowed_tail h))

lemma mult_le (bs : List Bin) (z : Env bs) (j : ℕ) : mult bs z j ≤ families bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hl : load b z.2 j ≤ 4+∑ q, (b.p q:ℝ) := by
      refine le_trans (sum_le_sum fun q _ => ?_) (by linarith : (∑ q, (b.p q:ℝ))≤4+∑ q, (b.p q:ℝ))
      have : (1:ℝ)≤b.p q := by exact_mod_cast b.pos q
      split_ifs <;> linarith
    exact mul_le_mul hl (ih z.1) (mult_nonneg ..) (by positivity)

lemma abs_stat {bs : List Bin} {S : Finset ℕ} {K B : ℝ} (u : ℕ→ℝ) (hB : 0≤B)
    (hu : ∀ j∈S, |u j|≤B) (h : Allowed K bs) (z : Env bs) : |stat bs S u z| ≤ S.card*(B*families bs) := by
  unfold stat; refine (abs_sum_le_sum_abs ..).trans ?_
  grw [sum_le_sum (fun j hj => show |u j*centered bs z j|≤ B*families bs by
    rw [abs_mul]; apply mul_le_mul (hu j hj) _ (abs_nonneg _) hB
    apply abs_sub_le_iff.mpr
    exact ⟨by linarith [mult_le bs z j, intensity_nonneg bs], by linarith [intensity_le_one h,mult_nonneg bs z j,one_le_families bs]⟩)]
  simp

/-- Empirical moment transfer uses the polynomial itself, not its clipped
version.  Here is the complete-phase moment on an arbitrary core subset. -/
theorem interval_moment {bs : List Bin} {S : Finset ℕ} {N : ℕ} {K D B : ℝ} (u : ℕ→ℝ) (k : ℕ)
    (hB : 0≤B) (hu : ∀ j∈S, |u j|≤B) (hN : S⊆range N) (hsep : Separated bs) (hD : 1≤D)
    (h : Allowed K bs) (hsize : 16*D^3*((4*D)^bs.length)^2 ≤ K) (hr : K ≤ N*price bs) :
    avg (fun z => |stat bs S u z|^k) ≤ (2*B*width bs D N)^k +
      (S.card*(B*families bs))^k * (2*S.card*(families bs*Real.exp (-D))) := by
  let t := 2*B*width bs D N
  let U := (S.card*(B*families bs))^k
  have h := weighted u hB hu hD (Nat.cast_nonneg _) (interval_fits hN hsep) h hsize hr
  have ht : 0≤ t := by dsimp [t]; have := width_nonneg (Nat.cast_nonneg N) (show 0≤D by linarith) ‹Allowed K bs›; positivity
  have hU : 0≤U := by dsimp [U]; have := (one_le_families bs).trans' zero_le_one; positivity
  change _ ≤ t^k + U*_
  calc
    _ ≤ avg (fun z : Env bs => t^k + U*(if t < |stat bs S u z| then 1 else 0)) := by
      refine avg_le fun z => ?_; split_ifs with hz
      · have hbd := abs_stat u hB hu ‹Allowed K bs› z
        simpa only [mul_one] using (pow_le_pow_left₀ (abs_nonneg _) hbd k).trans (by dsimp [U]; linarith [pow_nonneg ht k] : (↑S.card*(B*families bs))^k ≤ t^k+U)
      · simpa using pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hz) k
    _ = t^k + U*Pr (fun z => t < |stat bs S u z|) := by rw [Pr,avg_add,avg_const,avg_mul]
    _ ≤ _ := by gcongr

end Erdos970.Panel21
