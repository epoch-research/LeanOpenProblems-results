import Submission.E66CapIncidence
import Submission.E66CapBudget

/-!
# Numerical row and column caps on the clipped near antidiagonal

`C_B` is sparse even if a right gate is never passed. The geometry only has to supply the
candidate bound before testing the deleted left links, and their *actual tested product*.
It does not supply incidence counts, priced sums, disjointness or probabilistic stages.
The product saving is used only in the column. Summing by old era **before** comparing to
the buffer avoids losing the whole macro-period ratio at a promotion.
-/
noncomputable section
open E66Layout E66Layout.SitePlan E66BiGate E66Near E66Weight Finset Filter MeasureTheory
open scoped Classical Topology
namespace E66NearCaps

variable {P : SitePlan} {n k M B : ℕ} {S : Finset ℕ} {J : ℝ} {del : Address → Address → Finset Link}

def TagOK (P : SitePlan) (M x : ℕ) := 0 < P.tagMod (P.era x) ∧ P.tagMod (P.era x) ≤ M

/-- Only tests at represented pairs. In particular `tested` includes no absent era,
off-layout link or inactive prime in the available saving. -/
structure Inputs (P : SitePlan) (n : ℕ) (S : Finset ℕ) (del : Address → Address → Finset Link)
    (M : ℕ) (J : ℝ) : Prop where
  one_le : 1 ≤ J
  tags : ∀ a ∈ S, TagOK P M a ∧ TagOK P M (n-a)
  prices : ∀ a ∈ S, PriceBound P (P.era a) (P.idx (P.era a) a) ∧
    PriceBound P (P.era (n-a)) (P.idx (P.era (n-a)) (n-a))
  tested : ∀ a ∈ S, rootQ P (P.era (n-a)) / (J * rootQ P (P.era a)) ≤
    E66Far.testedProduct P (P.era a) (del (P.addr a) (P.addr (n-a)))

theorem Inputs.mono {T : Finset ℕ} (h : Inputs P n S del M J) (hT : T ⊆ S) : Inputs P n T del M J :=
  ⟨h.one_le, fun a ha ↦ h.tags a (hT ha), fun a ha ↦ h.prices a (hT ha), fun a ha ↦ h.tested a (hT ha)⟩

/-- The price hypotheses for the constructed plan are discharged on its actual links.
Changing `chance` does not change the period, address, or tested product. -/
theorem Inputs.of_modelPrices (hr : ∀ t, (P.layout t).Regular)
    (hp : ∀ t e, e ∈ (P.layout t).links → P.prime e.bits ≤ 2^e.bits) (hJ : 1 ≤ J)
    (ht : ∀ a ∈ S, TagOK P M a ∧ TagOK P M (n-a))
    (hprod : ∀ a ∈ S, rootQ P (P.era (n-a)) / (J * rootQ P (P.era a)) ≤
      E66Far.testedProduct P (P.era a) (del (P.addr a) (P.addr (n-a)))) :
    Inputs P.withModelPrices n S del M J :=
  ⟨hJ, ht, fun _ _ ↦ ⟨model_priceBound (hr _) (hp _) _, model_priceBound (hr _) (hp _) _⟩, hprod⟩

/-- Price product at arbitrary lower endpoints, useful also away from the near band. -/
theorem weight_le_grid {a b H G : ℕ} (h₀ : PriceBound P (P.era a) (P.idx (P.era a) a))
    (h₁ : PriceBound P (P.era b) (P.idx (P.era b) b)) (ha : H ≤ a) (hb : G ≤ b) :
    weight P (P.addr a) (P.addr b) ≤ (w H * w G) * (rootQ P (P.era a) * rootQ P (P.era b)) :=
  (mul_le_mul (h₀.le_site ha) (h₁.le_site hb) (P.chance _ _).property.1
    (mul_nonneg (w_pos _).le (rootQ_pos ..).le)).trans_eq (by ring)

theorem weight_le_new_period {a b H G : ℕ} (h₀ : PriceBound P (P.era a) (P.idx (P.era a) a))
    (h₁ : PriceBound P (P.era b) (P.idx (P.era b) b)) (ha : H ≤ a) (hb : G ≤ b)
    (hQ : (P.layout (P.era a)).period ≤ (P.layout (P.era b)).period) :
    weight P (P.addr a) (P.addr b) ≤ (w H * w G) * (P.layout (P.era b)).period := by
  have hroot : rootQ P (P.era a) ≤ rootQ P (P.era b) := by
    apply (sq_le_sq₀ (rootQ_pos ..).le (rootQ_pos ..).le).mp
    rw [rootQ_sq,rootQ_sq]; exact_mod_cast hQ
  apply (weight_le_grid h₀ h₁ ha hb).trans
  rw [← rootQ_sq, sq]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hroot (rootQ_pos ..).le) (mul_nonneg (w_pos _).le (w_pos _).le)

/-- The erased old-row tests turn the mixed root product into **J times the old period**.
This statement need not assume any divisibility of the two periods. -/
theorem weight_div_tested_le {a b H G : ℕ} {D : Finset Link}
    (h₀ : PriceBound P (P.era a) (P.idx (P.era a) a)) (h₁ : PriceBound P (P.era b) (P.idx (P.era b) b))
    (ha : H ≤ a) (hb : G ≤ b) (hJ : 0 < J)
    (hprod : rootQ P (P.era b) / (J * rootQ P (P.era a)) ≤ E66Far.testedProduct P (P.era a) D) :
    weight P (P.addr a) (P.addr b) / E66Far.testedProduct P (P.era a) D ≤
      (w H * w G) * J * (P.layout (P.era a)).period := by
  apply (div_le_iff₀ (E66Far.testedProduct_pos ..)).mpr
  have hs := (div_le_iff₀ (mul_pos hJ (rootQ_pos ..))).mp hprod
  apply (weight_le_grid h₀ h₁ ha hb).trans
  rw [← rootQ_sq]
  calc _ ≤ (w H*w G)*(rootQ P (P.era a)*(E66Far.testedProduct P (P.era a) D*(J*rootQ P (P.era a)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (rootQ_pos ..).le) (mul_nonneg (w_pos _).le (w_pos _).le)
       _ = _ := by ring

/-- Optional way to supply the product check from physical promoted monitors. `F` must
consist of distinct, tested, active old links whose bit widths cover the half-length gap.
Their literal native guard/repeat lifts (the pre-existing `E66Far.wraps`) are the only
loss charged to `J`. This does not assert the existence of such a monitor set. -/
theorem tested_of_wrapped_monitors {t u : ℕ} {D F : Finset Link} (hJ : 1 ≤ J)
    (ht : F ⊆ D ∩ P.activeLinks t)
    (hbits : (P.layout u).half ≤ (P.layout t).half + ∑ l ∈ F, l.bits)
    (hloss : (∏ l ∈ F, (E66Far.wraps l.xs.radix (P.guard l.bits) (P.prime l.bits) : ℝ)) ≤ J) :
    rootQ P u / (J * rootQ P t) ≤ E66Far.testedProduct P t D := by
  let lift (l : Link) := (E66Far.wraps l.xs.radix (P.guard l.bits) (P.prime l.bits):ℝ)
  have hpay (l : Link) : (2:ℝ)^l.bits ≤ lift l * P.prime l.bits := by
    let W := 2^l.bits
    let g := P.guard l.bits
    let p := P.prime l.bits
    have h := Nat.lt_div_mul_add (a := W) (Nat.mul_pos (P.guard_pos l.bits) (P.isPrime l.bits).pos)
    have h' : W ≤ (g*(W/(g*p)+1))*p := h.le.trans_eq (by dsimp only [g,p]; ring)
    calc (2:ℝ)^l.bits = (W:ℝ) := by simp [W]
         _ ≤ ((g*(W/(g*p)+1)*p:ℕ):ℝ) := Nat.cast_le.mpr h'
         _ = _ := Nat.cast_mul ..
  have hm : P.primeProduct F ≤ E66Far.testedProduct P t D :=
    prod_le_prod_of_subset_of_one_le ht (fun _ _ ↦ Nat.cast_nonneg _) (fun l _ _ ↦ by exact_mod_cast (P.isPrime l.bits).one_le)
  apply (div_le_iff₀ (mul_pos (zero_lt_one.trans_le hJ) (rootQ_pos ..))).mpr
  calc rootQ P u ≤ (2:ℝ)^((P.layout t).half + ∑ l ∈ F, l.bits) := pow_right_mono₀ (by norm_num) hbits
       _ = rootQ P t * ∏ l ∈ F, (2:ℝ)^l.bits := by rw [pow_add,prod_pow_eq_pow_sum]; rfl
       _ ≤ rootQ P t * ∏ l ∈ F, (lift l * P.prime l.bits) :=
         mul_le_mul_of_nonneg_left (prod_le_prod (fun _ _ ↦ by positivity) (fun l _ ↦ hpay l)) (rootQ_pos ..).le
       _ = rootQ P t * ((∏ l ∈ F, lift l) * P.primeProduct F) := by rw [prod_mul_distrib]; rfl
       _ ≤ rootQ P t * (J * E66Far.testedProduct P t D) :=
         mul_le_mul_of_nonneg_left (mul_le_mul hloss hm (P.primeProduct_pos _).le (zero_le_one.trans hJ)) (rootQ_pos ..).le
       _ = _ := by ring

/-- All physical periods to which the actual buffer applies have this priced size. -/
theorem buffered_price {q : ℕ} (h : 2^depth k * q ≤ nearStart k) :
    w (nearStart k)^2 * q ≤ ((k:ℝ)+3)/scale k := by
  have hH : nearStart k < 2^(k+1) := Nat.pow_lt_pow_right (by decide) (by omega : k-depth k < k+1)
  have hl := logShift_le_dyad hH
  have hb : scale k * (q:ℝ) ≤ nearStart k := by unfold scale; exact_mod_cast h
  have hratio : (q:ℝ)/((nearStart k:ℝ)+1) ≤ 1/scale k := by
    rw [div_le_div_iff₀ (by positivity) (scale_pos _)]
    linarith
  rw [w, Real.sq_sqrt (div_nonneg (logShift_pos _).le (by positivity))]
  calc _ = logShift (nearStart k) * ((q:ℝ)/((nearStart k:ℝ)+1)) := by ring
       _ ≤ ((k:ℝ)+3)*(1/scale k) := mul_le_mul (by linarith) hratio (by positivity) (by positivity)
       _ = _ := by ring

private def menu (P : SitePlan) (k : ℕ) : Finset ℕ := {P.era (nearStart k), P.era (nearStart k)+1}

private theorem mem_menu {x : ℕ} (hc : NearDyad P k) (hl : nearStart k ≤ x) (hu : x < 2^(k+1)) :
    P.era x ∈ menu P k := by simpa only [menu,mem_insert,mem_singleton] using hc.menu x hl hu

private theorem endpoint_bounds {a : ℕ} (ha : a ∈ leftnear P n k nearStart) (hn : n < 2^(k+1)) :
    (nearStart k ≤ a ∧ a < 2^(k+1)) ∧ (nearStart k ≤ n-a ∧ n-a < 2^(k+1)) := by
  have h := mem_leftnear_iff.mp ha
  omega

/-- Dyadic specialization of the literal row incidence count. -/
theorem card_rowNbr_near (hc : NearDyad P k) (hn : n < 2^(k+1)) (hS : S ⊆ leftnear P n k nearStart)
    (hM : ∀ a ∈ S, TagOK P M (n-a)) (hQ : ∀ a ∈ S, (P.layout (P.era a)).period ≤ (P.layout (P.era (n-a))).period)
    (d : Address) : (rowNbr P n S d).card ≤ 4*M := by
  have hc' := card_rowNbr_le (P := P) (d := d) (fun a ha _ ↦ mem_menu hc (endpoint_bounds (hS ha) hn).2.1
    (endpoint_bounds (hS ha) hn).2.2) (fun a ha _ ↦ hM a ha) (fun a ha he ↦ he ▸ hQ a ha)
  simpa [menu, ← Nat.mul_assoc] using hc'

/-- A single numerical envelope; 4M columns per row, at most 3M scaled rows per
old era and two old eras. The stronger factor 6 suffices instead of 12. -/
def capBound (k M B : ℕ) (J : ℝ) : ℝ := 6 * ((M:ℝ) * B * J) * ((k:ℝ)+3) / scale k

private theorem sum_real_le {α : Type*} (s : Finset α) (f : α → ℝ) (v : ℝ) (h : ∀ a ∈ s, f a ≤ v) :
    ∑ a ∈ s, f a ≤ (s.card:ℝ)*v := by simpa only [nsmul_eq_mul] using s.sum_le_card_nsmul f v h

/-- Counts and prices both stages of the **original f96 definitions**, on every address
(including absent ones). No geometric candidate assertion is used in this arithmetic. -/
theorem near_caps (hm : Monotone P.era) (hq : Monotone (fun t ↦ (P.layout t).period))
    (hc : NearDyad P k) (hn : n < 2^(k+1)) (hS : S ⊆ leftnear P n k nearStart)
    (h : Inputs P n S del M J) (B : ℕ) :
    (∀ d, rowCap P n S (C_B P n S B) d ≤ capBound k M B J) ∧
    (∀ e, colCap P S del (C_B P n S B) e ≤ capBound k M B J) := by
  let H := nearStart k
  let v := w H ^ 2
  let R := ((k:ℝ)+3)/scale k
  have hJ : 0 < J := zero_lt_one.trans_le h.one_le
  have hv : 0 ≤ v := sq_nonneg _
  have hR : 0 ≤ R := div_nonneg (by positivity) (scale_pos _).le
  have ho (a : ℕ) (ha : a ∈ S) : a < n-a := leftnear_ordered (hS ha)
  have hQ (a : ℕ) (ha : a ∈ S) := hq (hm (ho a ha).le)
  have hb (a : ℕ) (ha : a ∈ S) : v * (P.layout (P.era (n-a))).period ≤ R :=
    buffered_price (hc.buffer _ (endpoint_bounds (hS ha) hn).2.1 (endpoint_bounds (hS ha) hn).2.2)
  constructor
  · intro d
    rw [rowCap_sparse]
    have hnbr : ((rowNbr P n S d).card:ℝ) ≤ 4*M := by
      exact_mod_cast card_rowNbr_near hc hn hS (fun a ha ↦ (h.tags a ha).2) hQ d
    have hweight (e : Address) (he : e ∈ rowNbr P n S d) : weight P d e ≤ R := by
      obtain ⟨a,ha⟩ := mem_rowNbr.mp he
      obtain ⟨hs,rfl,rfl⟩ := mem_cell.mp ha
      have hi := endpoint_bounds (hS hs) hn
      simpa only [v,sq] using (weight_le_new_period (h.prices a hs).1 (h.prices a hs).2 hi.1.1 hi.2.1 (hQ a hs)).trans (by simpa only [v,H,sq] using hb a hs)
    apply (sum_real_le _ _ (R*B) (fun e he ↦ mul_le_mul_of_nonneg_right (hweight e he) (Nat.cast_nonneg _))).trans
    apply (mul_le_mul_of_nonneg_right hnbr (mul_nonneg hR (Nat.cast_nonneg _))).trans
    calc 4*(M:ℝ)*(R*B) ≤ 6*(M:ℝ)*B * J * R := by
           have h' := mul_le_mul_of_nonneg_left h.one_le (show 0 ≤ 6*(M:ℝ)*B by positivity)
           have h'' : 4*(M:ℝ)*B ≤ 6*(M:ℝ)*B*J := by nlinarith only [h',mul_nonneg (Nat.cast_nonneg (α := ℝ) M) (Nat.cast_nonneg (α := ℝ) B)]
           nlinarith only [mul_le_mul_of_nonneg_right h'' hR]
         _ = _ := by unfold capBound R; ring
  · intro e
    have hmemb (d : Address) (hd : d ∈ colNbr P n S e) : d.1 ∈ menu P k := by
      obtain ⟨a,ha⟩ := mem_colNbr.mp hd
      obtain ⟨hs,rfl,_⟩ := mem_cell.mp ha
      exact mem_menu hc (endpoint_bounds (hS hs) hn).1.1 (endpoint_bounds (hS hs) hn).1.2
    rw [colCap_sparse_eras hmemb]
    have hsum (t : ℕ) : ∑ d ∈ colEra P n S e t, weight P d e * B / E66Far.testedProduct P d.1 (del d e) ≤
        3*(M:ℝ)*B*J*R := by
      by_cases hocc : (colEra P n S e t).Nonempty
      · obtain ⟨d,hd⟩ := hocc
        obtain ⟨hd,ht⟩ := mem_filter.mp hd
        obtain ⟨a,ha⟩ := mem_colNbr.mp hd
        obtain ⟨hs,rfl,rfl⟩ := mem_cell.mp ha
        change P.era a = t at ht
        let p := (P.layout (P.era (n-a))).period
        let q := (P.layout t).period
        have hqp : q ≤ p := by simpa only [q,p,← ht] using hQ a hs
        have hcard := card_colEra_le_add_two (P := P) (e := P.addr (n-a)) (t := t)
          (fun x hx ↦ (ho x hx).le.trans (Nat.sub_le ..)) (fun x hx he _ ↦ by rw [← he]; exact (h.tags x hx).1)
        change (colEra P n S (P.addr (n-a)) t).card ≤ (2+p/q)*M at hcard
        have hscale : (colEra P n S (P.addr (n-a)) t).card*q ≤ (3*M)*p := calc
          _ ≤ ((2+p/q)*M)*q := Nat.mul_le_mul_right _ hcard
          _ = M*(2*q + p/q*q) := by ring
          _ ≤ M*(2*p+p) := Nat.mul_le_mul_left _ (by have := Nat.div_mul_le_self p q; omega)
          _ = _ := by ring
        have hterms (d : Address) (hd : d ∈ colEra P n S (P.addr (n-a)) t) :
            weight P d (P.addr (n-a))*B / E66Far.testedProduct P d.1 (del d (P.addr (n-a))) ≤ v*J*q*B := by
          obtain ⟨hd,hdt⟩ := mem_filter.mp hd
          obtain ⟨x,hx⟩ := mem_colNbr.mp hd
          obtain ⟨hsx,rfl,he⟩ := mem_cell.mp hx
          have hi := endpoint_bounds (hS hsx) hn
          have hw := weight_div_tested_le (h.prices x hsx).1 (h.prices x hsx).2 hi.1.1 hi.2.1 hJ (h.tested x hsx)
          change P.era x = t at hdt
          rw [← he]
          calc _ = weight P (P.addr x) (P.addr (n-x)) / E66Far.testedProduct P (P.era x) (del (P.addr x) (P.addr (n-x))) * B := mul_div_right_comm ..
               _ ≤ _ := by simpa only [v,H,sq,q,← hdt] using mul_le_mul_of_nonneg_right hw (Nat.cast_nonneg (α := ℝ) B)
        have hcast : ((colEra P n S (P.addr (n-a)) t).card:ℝ)*q ≤ (3*(M:ℝ))*p := by exact_mod_cast hscale
        apply (sum_real_le _ _ _ hterms).trans
        calc _ = (((colEra P n S (P.addr (n-a)) t).card:ℝ)*q) * (v*J*B) := by ring
             _ ≤ (3*(M:ℝ)*p) * (v*J*B) := mul_le_mul_of_nonneg_right hcast (by positivity)
             _ = (3*(M:ℝ)*B*J) * (v*p) := by ring
             _ ≤ _ := mul_le_mul_of_nonneg_left (hb a hs) (by positivity)
      · rw [not_nonempty_iff_eq_empty.mp hocc, sum_empty]; positivity
    apply (sum_real_le _ _ _ (fun t _ ↦ hsum t)).trans
    have htwo : (menu P k).card = 2 := by simp [menu]
    rw [htwo]; push_cast
    unfold capBound R
    exact le_of_eq (by ring)

/-- Clock transport for monotonicity of the physical periods; no monotonicity of tags or
of the volatile shifts is involved. -/
theorem period_mono_of_time {C : E66Time.Calendar} {w : ℕ → ℕ} (h : C.Geometry w)
    (hq : ∀ t, (P.layout t).period = C.Q t) : Monotone (fun t ↦ (P.layout t).period) := by
  intro t u htu
  simp only [hq]
  exact Nat.le_of_dvd (C.Q_pos _) (h.Q_dvd_Q htu)

/-- Two-sided f96 concentration for the actual near mass or any deterministic near subwindow. -/
theorem measure_near (hm : Monotone P.era) (hq : Monotone (fun t ↦ (P.layout t).period))
    (hcal : NearDyad P k) (hn : n < 2^(k+1)) (hS : S ⊆ leftnear P n k nearStart) (h : Inputs P n S del M J)
    (hc : Cap P n S del (C_B P n S B)) (hu : Units P n S del) {ε A L : ℝ} (hε : 0 < ε) (hA : 0 < A) (hL : 0 ≤ L)
    (hb : capBound k M B J ≤ E66Hub.cap ε A) (hmean : mean P n S ≤ A*L) :
    P.tableLaw.real {x | ε*L ≤ |mass P n S x - mean P n S|} ≤ 2 * Real.exp (-3*L) := by
  have H := near_caps hm hq hcal hn hS h B
  exact measure_abs_sub_mean ((leftnear_sites hm n k nearStart).mono hS) hc hu hε hA hL
    (fun d _ ↦ (H.1 d).trans hb) (fun e _ ↦ (H.2 e).trans hb) hmean

/-- Tiny-mean f96 tail on a deterministic bad window. All candidate, price, and monitor
checks can be inherited from a larger near support; only the mean here is the bad mean. -/
theorem measure_bad {T : Finset ℕ} (hm : Monotone P.era) (hq : Monotone (fun t ↦ (P.layout t).period))
    (hcal : NearDyad P k) (hn : n < 2^(k+1)) (hS : S ⊆ leftnear P n k nearStart) (hT : T ⊆ S)
    (h : Inputs P n S del M J) (hc : Cap P n S del (C_B P n S B)) (hu : Units P n S del)
    {η L : ℝ} (hη : 0 < η) (hL : 0 ≤ L) (hb : capBound k M B J ≤ η/2000) (hmean : mean P n T ≤ η*L/2) :
    P.tableLaw.real {x | η*L ≤ mass P n T x} ≤ Real.exp (-3*L) := by
  have hs := hT.trans hS
  have H := near_caps hm hq hcal hn hs (h.mono hT) B
  exact measure_upper_tiny ((leftnear_sites hm n k nearStart).mono hs) (cap_sparse_mono hc hT) (hu.mono hT) hη hL
    (fun d _ ↦ (H.1 d).trans hb) (fun e _ ↦ (H.2 e).trans hb) hmean

/-- The uniform unclipped price equation on both sides of every late near window. -/
theorem eventually_near_priceAt_of_time {C : E66Time.Calendar} {level : ℕ → ℕ}
    (he : P.era = C.era) (hq : ∀ t, (P.layout t).period = C.Q t) (h : C.Geometry (E66Time.width level))
    (hj : ∀ n, level n ≤ n) (hd : E66Time.PolyBound (E66Time.pieces level)) (hN : E66Time.PolyBound C.N)
    (hL : E66Time.PolyBound C.L) (hr : ∀ t, (P.layout t).Regular)
    (hp : ∀ t e, e ∈ (P.layout t).links → P.prime e.bits ≤ 2^e.bits) :
    ∀ᶠ k in atTop, ∀ n a, a ∈ leftnear P n k nearStart →
      P.withModelPrices.PriceAt (P.era a) a ∧ P.withModelPrices.PriceAt (P.era (n-a)) (n-a) := by
  obtain ⟨a₀,ha₀⟩ := (eventually_priceAt_of_time he hq h hj hd hN hL hr hp).exists_forall_of_atTop
  filter_upwards [E66Time.nearStart_tendsto.eventually_ge_atTop a₀] with k hk n a ha
  have ha' := mem_leftnear_iff.mp ha
  exact ⟨ha₀ _ (hk.trans ha'.1),ha₀ _ ((hk.trans ha'.1).trans ha'.2.1.le)⟩

section Eventual
open Asymptotics Real
variable {m b : ℕ → ℕ} {loss D : ℕ → ℝ}

/-- Both inequalities concern the literal definitions of the original sparse caps. -/
abbrev CapsLe (P : SitePlan) (n : ℕ) (S : Finset ℕ) (del : Address → Address → Finset Link) (B : ℕ) (u : ℝ) :=
  (∀ d, rowCap P n S (C_B P n S B) d ≤ u) ∧ (∀ e, colCap P S del (C_B P n S B) e ≤ u)

theorem eventually_capBound_le_exp (hF : SubexpBudget (fun k ↦ (m k:ℝ)*b k*loss k))
    (hD : D =O[atTop] quadScale) (K : ℝ) :
    ∀ᶠ k in atTop, capBound k (m k) (b k) (loss k) ≤ exp (-K * D k)/2000 :=
  eventually_budget_le_exp_div hF hD K (by norm_num)

/-- Named uniform exponential threshold. The polynomial case uses `subexp_of_polynomial`;
`subexp_of_le_exp_littleO` handles a general exponent `o(depth)`. The target dyad, candidate
subset and deleted monitors are not fixed before choosing the eventual threshold. -/
theorem eventually_caps_le_exp (hm : Monotone P.era) (hq : Monotone (fun t ↦ (P.layout t).period))
    (hcal : ∀ᶠ k in atTop, NearDyad P k) (hF : SubexpBudget (fun k ↦ (m k:ℝ)*b k*loss k))
    (hD : D =O[atTop] quadScale) (K : ℝ) :
    ∀ᶠ k in atTop, ∀ {n S del}, n < 2^(k+1) → S ⊆ leftnear P n k nearStart → Inputs P n S del (m k) (loss k) →
      CapsLe P n S del (b k) (exp (-K * D k)/2000) := by
  filter_upwards [hcal,eventually_capBound_le_exp hF hD K] with k hc hb n S del hn hS h
  have H := near_caps hm hq hc hn hS h (b k)
  exact ⟨fun d ↦ (H.1 d).trans hb,fun e ↦ (H.2 e).trans hb⟩

/-- f79 discharges the physical two-era menu, common buffer, and both monotonicities.
Instantiate with `P.withModelPrices` and `Inputs.of_modelPrices` for constructed chances. -/
theorem eventually_caps_le_exp_of_time {C : E66Time.Calendar} {level : ℕ → ℕ}
    (he : P.era = C.era) (hq : ∀ t, (P.layout t).period = C.Q t) (h : C.Geometry (E66Time.width level))
    (hj : ∀ n, level n ≤ n) (hd : E66Time.PolyBound (E66Time.pieces level)) (hN : E66Time.PolyBound C.N)
    (hL : E66Time.PolyBound C.L) (hspace : ∀ᶠ n in atTop, (n+1)^4 ≤ C.L n)
    (hF : SubexpBudget (fun k ↦ (m k:ℝ)*b k*loss k)) (hD : D =O[atTop] quadScale) (K : ℝ) :
    ∀ᶠ k in atTop, ∀ {n S del}, n < 2^(k+1) → S ⊆ leftnear P n k nearStart → Inputs P n S del (m k) (loss k) →
      CapsLe P n S del (b k) (exp (-K * D k)/2000) :=
  eventually_caps_le_exp (he ▸ C.era_mono) (period_mono_of_time h hq)
    (eventually_nearDyad_of_time he hq h hj hd hN hL hspace) hF hD K

/-- At tolerance `η=exp(-K*D)` one needs not just `η/2000` but also `η²/(1000*A)`
for the two-sided tail. Both thresholds follow from the same subexponential loss. -/
theorem eventually_stage_thresholds (hF : SubexpBudget (fun k ↦ (m k:ℝ)*b k*loss k))
    (hD : D =O[atTop] quadScale) (K : ℝ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ k in atTop, let η := exp (-K * D k); let U := capBound k (m k) (b k) (loss k)
      U ≤ E66Hub.cap η A ∧ U ≤ η/2000 := by
  filter_upwards [eventually_capBound_le_exp hF hD K,
    eventually_budget_le_exp_div hF hD (2*K) (mul_pos (by norm_num : (0:ℝ)<1000) hA)] with k h₁ h₂
  refine ⟨?_,h₁⟩
  rw [E66Hub.cap, ← min_div_div_right (by norm_num : (0:ℝ) ≤ 1000)]
  refine le_min (h₁.trans (by linarith only [exp_pos (-K*D k)])) ?_
  apply h₂.trans_eq
  rw [sq, ← exp_add,div_div,mul_comm A 1000]
  congr 2
  ring

/-- Eventual master-table concentration at an exponential tolerance. Only the two
appropriate first moments, raw incident-cell candidate cap, actual tested-product lower
bound and physical unit tests remain. There is no small-cap hypothesis in either tail. -/
theorem eventually_concentration (hm : Monotone P.era) (hq : Monotone (fun t ↦ (P.layout t).period))
    (hcal : ∀ᶠ k in atTop, NearDyad P k) (hF : SubexpBudget (fun k ↦ (m k:ℝ)*b k*loss k))
    (hD : D =O[atTop] quadScale) (K : ℝ) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ k in atTop, ∀ {n S del}, n < 2^(k+1) → S ⊆ leftnear P n k nearStart → Inputs P n S del (m k) (loss k) →
      Cap P n S del (C_B P n S (b k)) → Units P n S del → ∀ L : ℝ, 0 ≤ L → let η := exp (-K*D k)
      (mean P n S ≤ A*L → P.tableLaw.real {x | η*L ≤ |mass P n S x - mean P n S|} ≤ 2*exp (-3*L)) ∧
      (∀ T ⊆ S, mean P n T ≤ η*L/2 → P.tableLaw.real {x | η*L ≤ mass P n T x} ≤ exp (-3*L)) := by
  filter_upwards [hcal,eventually_stage_thresholds hF hD K hA] with k hc hb n S del hn hS h hcap hu L hL
  exact ⟨measure_near hm hq hc hn hS h hcap hu (exp_pos _) hA hL hb.1,
    fun _ hT ↦ measure_bad hm hq hc hn hS hT h hcap hu (exp_pos _) hL hb.2⟩

end Eventual
end E66NearCaps
