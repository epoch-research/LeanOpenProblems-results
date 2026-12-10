import Submission.Proof.PrimeBank15

/-! Real cofactor-row diagnostic. The observed small-prime mask is not presumed to have
its Euler volume: a failure of that model is an explicit alternative. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace Erdos970.Row15
open Filter Finset Erdos970.Mertens10 Erdos970.PrimeBank15 Erdos970.PrimeTable15 Erdos970.CostPoly15 Erdos970.ShelfGrid15
open scoped Classical Topology
noncomputable section

def small (w:ℝ) := primeBand 0 w

def medium (w:ℝ) := primeBand w (w^2)

def V (P : Finset ℕ) := ∏p∈P, (1-(p:ℝ)⁻¹)

def D (w:ℝ) := W (cost (stride w)) (g w) (stride w * J)

def clip (w:ℝ) (t:ℕ) := if t<499 then (1/2:ℝ) else D w t

def hits (H : ℕ→ℕ→Prop) (j p : ℕ) : ℝ := if H j p then 1 else 0

def avoid (H : ℕ→ℕ→Prop) (P : Finset ℕ) (n : ℕ) := (range n).filter (fun j ↦ ∀ p∈P,¬H j p)

/-- Real symmetric profile and its model on the *observed* tiny mask. -/
def defect (H : ℕ→ℕ→Prop) (w:ℝ) (n:ℕ) (l : List ℕ) :=
  let I := avoid H (small w) n
  total I (fun _ ↦ 1) (hits H) (primeCost w) (medium w) l - I.card * hist (primeCost w) (medium w) (fun p ↦ (p:ℝ)⁻¹) l

private lemma prime_split (w:ℝ) (hw : 1≤w) : Disjoint (small w) (medium w) ∧ small w ∪ medium w = small (w^2) := by
  have hh : 0≤w := by linarith
  have hle : w≤w^2 := by nlinarith
  constructor
  · apply disjoint_left.mpr; intro p hp hq
    have h1 := ((mem_primeBand (by norm_num) hh).mp hp).2.2
    have h2 := ((mem_primeBand hh (by positivity)).mp hq).2.1
    linarith
  · ext p; by_cases h1 : (p:ℝ)≤w
    · simp only [small,medium,mem_union,mem_primeBand (by norm_num: 0≤(0:ℝ)) hh,mem_primeBand hh (sq_nonneg w),mem_primeBand (by norm_num: 0≤(0:ℝ)) (sq_nonneg w)]
      constructor
      · rintro (⟨hp,h2,h3⟩|⟨_,_,_⟩) <;> refine ⟨by tauto,by linarith,by linarith⟩
      · rintro ⟨hp,h2,h3⟩; exact Or.inl ⟨hp,h2,h1⟩
    · simp only [small,medium,mem_union,mem_primeBand (by norm_num: 0≤(0:ℝ)) hh,mem_primeBand hh (sq_nonneg w),mem_primeBand (by norm_num: 0≤(0:ℝ)) (sq_nonneg w)]
      constructor
      · rintro (⟨_,_,h⟩|⟨hp,h2,h3⟩)
        · exact (h1 h).elim
        · exact ⟨hp,by linarith,h3⟩
      · rintro ⟨hp,h2,h3⟩; exact Or.inr ⟨hp,lt_of_not_ge h1,h3⟩

theorem volume_split {w:ℝ} (hw : 1≤w) : V (small (w^2)) = V (small w)*V (medium w) := by
  obtain ⟨hd,he⟩ := prime_split w hw; rw [←he,V,prod_union hd]; rfl

private theorem V_prob (P : Finset ℕ) (hp : ∀ p∈P,p.Prime) : 0≤V P ∧ V P≤1 := by
  have hl p (hh : p∈P) : 0≤1-(p:ℝ)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (hp p hh).one_le))
  exact ⟨prod_nonneg hl,prod_le_one hl (fun p _ ↦ by exact sub_le_self _ (inv_nonneg.mpr (Nat.cast_nonneg p)))⟩

private theorem apply_split (I : Finset ℕ) (P : Finset ℕ) (H : ℕ→ℕ→Prop) :
    ∑ j∈I, ∏ p∈P,(1-hits H j p) = ((I.filter (fun j ↦ ∀ p∈P,¬H j p)).card:ℝ) := by
  have hs : ((I.filter (fun j ↦ ∀ p∈P,¬H j p)).card:ℝ) = ∑ j∈I, if (∀ p∈P,¬H j p) then (1:ℝ) else 0 := by rw [←sum_filter]; simp
  rw [hs]; apply sum_congr rfl; intro j _
  by_cases h:∀ p∈P,¬H j p
  · rw [if_pos h]; exact prod_eq_one (fun p hp ↦ by simp [hits,h p hp])
  · push Not at h
    obtain ⟨p,hp,he⟩ := h
    have : ¬∀p∈P,¬H j p := fun hc ↦ hc p hp he
    rw [if_neg this]; exact prod_eq_zero hp (show 1-hits H j p=0 by simp [hits,he])

/-- No reinterpretation of actual test semantics when passing through both masks. -/
theorem survivors {w:ℝ} (hw : 1≤w) (H : ℕ→ℕ→Prop) (n:ℕ) :
    (∑ j∈avoid H (small w) n, ∏ p∈medium w,(1-hits H j p)) = ((avoid H (small (w^2)) n).card:ℝ) := by
  rw [apply_split,←(prime_split w hw).2]
  congr 2; ext j; simp [avoid]; aesop

private theorem D_prob : ∀ᶠ w:ℝ in atTop, ∀ t,0≤D w t ∧ D w t≤1 := by
  have h := power_mass 1 2 (by norm_num) (by norm_num)
  have hsum : ∀ᶠ w:ℝ in atTop, (∑ p∈primeBand w (w^2),(p:ℝ)⁻¹) < 1 := by
    simpa using h.eventually_lt_const (show Real.log (2/1:ℝ)<1 by rw [div_one]; linarith [Real.log_two_lt_d9])
  filter_upwards [hsum,eventually_ge_atTop (1:ℝ)] with w hh hw t
  have hg : ∀ i,0≤g w i ∧ g w i≤1 := by apply prob_lift; intro j p hp; exact ⟨by positivity, inv_le_one_of_one_le₀ (by exact_mod_cast (shell_prime _ _ _ hp).one_le)⟩
  have hs : (∑ i∈range (stride w*J), g w i) ≤ 1 := by
    unfold g; rw [full_sum _ (by unfold stride; omega) _ _ _ (shell_range w hw),shell_sum w hw,edge_last]; exact hh.le
  exact ⟨W_nonneg _ _ hg _ _,W_le_one _ (mono_cost _) _ (fun i ↦ (hg i).1) _ _ hs⟩

private theorem center_miss (A S q z D e : ℝ) (hq : 0≤q ∧ q≤1) (hpos : 0≤D) (hD : D≤1)
    (hd : |S-z|≤e) (he : |A-S*q| ≤ S*D+e) : |A-z*q|≤ z*D+3*e := by
  have hE : 0≤e := (abs_nonneg _).trans hd
  have hr := abs_le.mp hd
  have hm : S*D≤z*D+e := by nlinarith [mul_nonneg hpos (by linarith : 0≤z+e-S),mul_nonneg hE (sub_nonneg.mpr hD)]
  have hq' := abs_le.mp he
  have h1 := mul_le_mul_of_nonneg_right hr.1 hq.1
  have h2 := mul_le_mul_of_nonneg_right hr.2 hq.1
  have h3 := mul_le_of_le_one_right hE hq.2
  rw [abs_le]; constructor <;> nlinarith

private theorem rounded {n m v q d δ α c A : ℝ} (hm:0≤ m) (hv:0≤v) (hq:0≤q ∧ q≤1) (hd:0≤d ∧ d≤1)
    (hα:0≤α) (hc:0≤c) (hf : |n-m|≤1) (hlarge : 1≤ m*c) (hslack : 3*α+3*c≤δ) (hdlt : δ≤1)
    (ha : |A-n*v*q|≤n*v*(d+3*α)) : |A-m*v*q|≤ m*v*(d+δ) := by
  have h1 : |A-m*v*q| ≤ |A-n*v*q| + v := by
    calc
      _ = |(A-n*v*q)+(n-m)*(v*q)| := by congr 1; ring
      _ ≤ _ := (abs_add_le ..).trans (add_le_add le_rfl (by
        rw [abs_mul,abs_of_nonneg (mul_nonneg hv hq.1)]
        exact (mul_le_of_le_one_left (mul_nonneg hv hq.1) hf).trans (mul_le_of_le_one_right hv hq.2)))
  have hh : n*v*(d+3*α) ≤ (m+1)*v*(d+3*α) := by
    apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hf).2]) hv) (by linarith [hd.1])
  have hrest : v*(d+3*α) + v ≤ 3*v := by nlinarith [mul_nonneg hv (by linarith [hd.2] : 0≤2-(d+3*α))]
  have hsize : 3*v≤3*m*c*v := by nlinarith [mul_nonneg hv (sub_nonneg.mpr hlarge)]
  have hdelt : m*v*(3*α+3*c) ≤ m*v*δ := mul_le_mul_of_nonneg_left hslack (mul_nonneg hm hv)
  linarith only [h1,ha,hh,hrest,hsize,hdelt]

/-- Complete tolerant observer for ANY row: model q is not assumed to be exactly 1/2,
cardinality n may differ from the real expected cofactor length y by one, and neither
core nor factorial-moment statistics are assumed accurate. -/
theorem row_diagnostic (T : ℕ) (δ : ℝ) (hδ : 0<δ) (hd1 : δ≤1) :
    ∃ c>0, ∀ᶠ w:ℝ in atTop, ∀ n:ℕ, ∀ y:ℝ, 0≤y → |(n:ℝ)-y|≤1 → 1≤y*c →
      ∀ (H : ℕ→ℕ→Prop) (t : ℕ), t≤T →
      |((avoid H (small (w^2)) n).card:ℝ) - y*V (small (w^2))| ≤ y*V (small w)*(clip w t+δ) ∨
      c*n*V (small w) < |((avoid H (small w) n).card:ℝ)-n*V (small w)| ∨
      ∃ l∈words T T, l≠[] ∧ l.sum≤t ∧ c*n*V (small w) < |defect H w n l| := by
  let m : ℝ := (words T T).card
  let c := δ/(10*(1+m))
  have hm : 0≤ m := Nat.cast_nonneg _
  have hc : 0<c := by dsimp [c]; positivity
  let α := (1+m)*c
  have hα : 0≤α := mul_nonneg (by linarith) hc.le
  have heq : α = δ/10 := by dsimp [α,c]; field_simp
  have hca : c≤α := by dsimp [α]; nlinarith [mul_nonneg hm hc.le]
  have hslack : 3*α+3*c≤δ := by linarith
  refine ⟨c,hc,?_⟩
  filter_upwards [D_prob,eventually_ge_atTop (1:ℝ),Metric.tendsto_nhds.mp half_product c hc] with w hD hw hhalf n y hy hf hs H t hT
  have hhalf' : |V (medium w)-1/2|≤c := by simpa only [Real.dist_eq,g,prime_product w hw,V,medium] using hhalf.le
  let U := ((avoid H (small w) n).card:ℝ)
  let z := (n:ℝ)*V (small w)
  let A := ((avoid H (small (w^2)) n).card:ℝ)
  let q := V (medium w)
  have hq := V_prob (medium w) (fun _ hp ↦ (mem_filter.mp hp).2)
  have hv := (V_prob (small w) (fun _ hp ↦ (mem_filter.mp hp).2)).1
  have hz : 0≤z := mul_nonneg (by positivity) hv
  have hqp : 0≤q ∧ q≤1 := hq
  have hc' : c*n*V (small w)=c*z := by dsimp [z]; ring
  rw [hc']; by_cases hcore : c*z < |U-z|
  · exact Or.inr (Or.inl hcore)
  by_cases hmass : U*D w t+m*(c*z) < |A-U*q|
  · obtain ⟨l,hl,hne,hsum,hdisp⟩ := prime_witness w hw (avoid H (small w) n) (fun _ ↦ 1)
      (by simp) (hits H) (fun j _ p ↦ by simp [hits]; split_ifs <;> norm_num) t T hT (c*z) (mul_nonneg hc.le hz) (by
        simp only [sum_const,nsmul_eq_mul,mul_one,one_mul]
        change U*D w t + m*(c*z) < |(∑ j∈avoid H (small w) n,∏ p∈medium w,(1-hits H j p)) - U*q|
        rw [survivors hw]; exact hmass)
    exact Or.inr (Or.inr ⟨l,hl,hne,hsum,by simpa [defect,medium] using hdisp⟩)
  left
  have core := le_of_not_gt hcore
  have hdef := le_of_not_gt hmass
  have htest : |A-z*q|≤ z*(clip w t+3*α) := by
    by_cases hfit : t < 499
    · have al : 0≤A := by dsimp [A]; positivity
      have au : A≤U := by
        apply Nat.cast_le.mpr; apply card_le_card; intro i hi
        obtain ⟨hn,hh⟩ := mem_filter.mp hi; exact mem_filter.mpr ⟨hn,fun p hp ↦ hh p ((prime_split _ hw).2 ▸ mem_union_left _ hp)⟩
      change |q-1/2|≤c at hhalf'
      have qr := abs_le.mp hhalf'; have ur := abs_le.mp core
      rw [clip,if_pos hfit,abs_le]; constructor <;> nlinarith [mul_nonneg hz (by linarith [qr.1] : 0≤q-(1/2-c)),mul_nonneg hz (by linarith [qr.2] : 0≤1/2+c-q),mul_nonneg hz (sub_nonneg.mpr hca)]
    · rw [clip,if_neg hfit]
      have he : c*z≤α*z := mul_le_mul_of_nonneg_right hca hz
      have ht' : m*(c*z)≤α*z := by dsimp [α]; nlinarith [mul_nonneg hc.le hz]
      exact (center_miss A U q z (D w t) (α*z) hqp (hD t).1 (hD t).2 (core.trans he) (hdef.trans (by linarith))).trans (by linarith)
  have hcpx : 0≤clip w t ∧ clip w t≤1 := by
    by_cases h : t<499
    · norm_num [clip,h]
    · simpa [clip,h] using hD t
  have hh := rounded hy hv hqp hcpx hα hc.le hf hs hslack hd1 htest
  simpa only [A,volume_split hw,mul_assoc,q] using hh

#print axioms row_diagnostic
end
end Erdos970.Row15
