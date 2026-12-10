import Submission.E66MediumWindow

/-!
# Summable old-address prices

The old macro number is retained, rather than taking the maximum price times the total
number of old rows. Summing `1/sqrt(j+1)` telescopically is slightly sharper than
summing the dyadic shells `[A,2A)` individually. No assumptions about old tag recovery.
-/
noncomputable section
open E66Layout E66Layout.SitePlan E66BiGate E66Near E66NearCaps E66Weight Finset Real
open scoped Classical
namespace E66Medium

variable {P : SitePlan} {n k x a : ℕ} {T : Finset ℕ}

/-- Coefficient remaining from old period and old macro age after paying the deleted
monitors. We sum this over the *actual* left addresses. -/
def oldFactor (P : SitePlan) (d : Address) : ℝ := rootQ P d.1 / √((d.2.1:ℝ)+1)

lemma oldFactor_nonneg (P : SitePlan) (d : Address) : 0 ≤ oldFactor P d :=
  div_nonneg (rootQ_pos ..).le (sqrt_nonneg _)

lemma sum_sqrt_inv (L : ℕ) : ∑ j ∈ range L, (1:ℝ) / √((j:ℝ)+1) ≤ 2*√(L:ℝ) := by
  induction L with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have hp : 0 < √((j:ℝ)+1) := by positivity
    have h : 1 / √((j:ℝ)+1) ≤ 2*(√((j:ℝ)+1) - √(j:ℝ)) := by
      apply (div_le_iff₀ hp).mpr
      nlinarith only [sq_sqrt (by positivity : 0 ≤ (j:ℝ)+1), sq_sqrt (Nat.cast_nonneg (α := ℝ) j),
        sq_nonneg (√((j:ℝ)+1)-√(j:ℝ))]
    linarith

private lemma weight_sqrt (hu : logShift x ≤ (k:ℝ)+3) : w x * √(x:ℝ) ≤ √((k:ℝ)+3) := by
  apply le_sqrt_of_sq_le
  rw [mul_pow, w, sq_sqrt (div_nonneg (logShift_pos _).le (by positivity)), sq_sqrt (Nat.cast_nonneg _),
    div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) x), Nat.cast_nonneg (α := ℝ) k]

/-- The actual macro price at index `j`, in units of `1/sqrt(j+1)`. -/
theorem beta_age (hp : PriceBound P (P.era x) (P.idx (P.era x) x)) (hx : x < 2^(k+1))
    (hq : (P.layout (P.era x)).period ≤ x) :
    beta P (P.addr x) * √((P.idx (P.era x) x:ℝ)+1) ≤ √((k:ℝ)+3) := by
  let q := (P.layout (P.era x)).period
  let j := P.idx (P.era x) x
  let u := (j+1)*q
  have hbase : j*q ≤ x := Nat.div_mul_le_self ..
  have hu : u < 2^((k+1)+1) := by dsimp only [u]; rw [Nat.add_mul,Nat.one_mul,pow_succ]; change q ≤ x at hq; omega
  have hlog := logShift_le_dyad hu
  have hr : √(q:ℝ) = rootQ P (P.era x) := by rw [← rootQ_sq, Real.sqrt_sq (rootQ_pos ..).le]
  have hs : √(u:ℝ) = √((j:ℝ)+1)*rootQ P (P.era x) := by
    simp only [u,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Real.sqrt_mul (by positivity : 0 ≤ (j:ℝ)+1),hr]
  apply (mul_le_mul_of_nonneg_right hp (sqrt_nonneg _)).trans
  change w u * rootQ P (P.era x) * √((j:ℝ)+1) ≤ _
  rw [mul_assoc,mul_comm (rootQ ..),← hs]
  apply weight_sqrt
  push_cast at hlog; linarith

private lemma beta_right (hp : PriceBound P (P.era (n-a)) (P.idx (P.era (n-a)) (n-a)))
    (hlo : 2^k ≤ n) (hi : n < 2^(k+1)) (ho : a < n-a) :
    beta P (P.addr (n-a)) * √((2:ℝ)^k) ≤ 2*√((k:ℝ)+3)*rootQ P (P.era (n-a)) := by
  have hnb : 2^k ≤ 4*(n-a) := by omega
  have hn : √((2:ℝ)^k) ≤ 2*√((n-a:ℕ):ℝ) := by
    apply sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,sq_sqrt (Nat.cast_nonneg _)]; norm_num; exact_mod_cast hnb
  have hl := logShift_le_dyad ((Nat.sub_le n a).trans_lt hi)
  have hw := weight_sqrt (x := n-a) (k := k) (by linarith)
  apply (mul_le_mul (hp.le_site le_rfl) hn (sqrt_nonneg _) (mul_nonneg (w_pos _).le (rootQ_pos ..).le)).trans
  nlinarith only [mul_le_mul_of_nonneg_right hw (rootQ_pos P (P.era (n-a))).le]

/-- The saved cell price in old-grid units. Here `sqrt(2^k)` is a common dyad-wide
normalizer; the new period has cancelled against its own tested product. -/
theorem saved_price {D : Finset Link} {J : ℝ}
    (hl : PriceBound P (P.era a) (P.idx (P.era a) a))
    (hr : PriceBound P (P.era (n-a)) (P.idx (P.era (n-a)) (n-a)))
    (hJ : 0 < J) (hprod : rootQ P (P.era (n-a)) / (J * rootQ P (P.era a)) ≤ E66Far.testedProduct P (P.era a) D)
    (hlo : 2^k ≤ n) (hi : n < 2^(k+1)) (ho : a < n-a) (hq : (P.layout (P.era a)).period ≤ a) :
    weight P (P.addr a) (P.addr (n-a)) / E66Far.testedProduct P (P.era a) D ≤
      (2*((k:ℝ)+3)*J / √((2:ℝ)^k))*oldFactor P (P.addr a) := by
  have h₀ := beta_age hl (ho.trans ((Nat.sub_le ..).trans_lt hi)) hq
  have h₁ := beta_right hr hlo hi ho
  have hp := (div_le_iff₀ (mul_pos hJ (rootQ_pos ..))).mp hprod
  have hmul := mul_le_mul h₀ h₁ (mul_nonneg (P.chance _ _).property.1 (sqrt_nonneg _)) (sqrt_nonneg _)
  have h := mul_le_mul_of_nonneg_left hp (show 0 ≤ 2*((k:ℝ)+3) by positivity)
  unfold weight oldFactor
  change _ ≤ _ * (rootQ P (P.era a) / √((P.idx (P.era a) a:ℝ)+1))
  rw [div_mul_div_comm,div_le_div_iff₀ (E66Far.testedProduct_pos ..) (mul_pos (by positivity) (by positivity))]
  nlinarith only [hmul,h, congrArg (fun z : ℝ ↦ z*rootQ P (P.era (n-a))) (sq_sqrt (by positivity : 0 ≤ (k:ℝ)+3))]

/-- The exact sitewise version with both `+1` factors, before summing by macro.
Unlike the macro majorant this need not use any age or dyad assumption. -/
theorem saved_price_site {D : Finset Link} {J : ℝ} (han : a ≤ n-a)
    (hl : PriceBound P (P.era a) (P.idx (P.era a) a))
    (hr : PriceBound P (P.era (n-a)) (P.idx (P.era (n-a)) (n-a)))
    (hJ : 0 < J) (hprod : rootQ P (P.era (n-a)) / (J * rootQ P (P.era a)) ≤ E66Far.testedProduct P (P.era a) D) :
    weight P (P.addr a) (P.addr (n-a)) / E66Far.testedProduct P (P.era a) D ≤
      J * (P.layout (P.era a)).period * logShift n / √(((a:ℝ)+1)*(((n-a:ℕ):ℝ)+1)) := by
  apply (weight_div_tested_le hl hr le_rfl le_rfl hJ hprod).trans
  have hs := E66Window.w_mul_le_edgeScale (han.trans (Nat.sub_le ..)) le_rfl han
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs hJ.le) (Nat.cast_nonneg _)).trans_eq (by unfold E66Window.edgeScale; ring)

/-- Every actual row in an old-era slice is a quotient/tag pair in this explicit box. -/
private lemma rows_box {S : Finset ℕ} {H M t : ℕ} (hH : ∀ a ∈ S, a < H) (hM : ∀ a ∈ S, TagOK P M a) :
    (lefts P S).filter (fun d ↦ d.1 = t) ⊆
      ((range (H/(P.layout t).period+1)) ×ˢ range M).image (Prod.mk t) := by
  intro d hd
  obtain ⟨hd, ht⟩ := mem_filter.mp hd
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
  change P.era a = t at ht
  subst t
  exact mem_image.mpr ⟨(_, _),mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hH a ha).le)),
    mem_range.mpr ((Nat.mod_lt _ (hM a ha).1).trans_le (hM a ha).2)⟩,rfl⟩

/-- In a dyadic `[A,2A)` shell at one old epoch, the true number of labelled rows
multiplied by that epoch's `q` is at most `3*M*A`, whenever `q≤A`. -/
theorem card_rows_shell {S : Finset ℕ} {A M t : ℕ} (hA : ∀ a ∈ S, a < 2*A)
    (hM : ∀ a ∈ S, TagOK P M a) (hq : (P.layout t).period ≤ A) :
    ((lefts P S).filter (fun d ↦ d.1 = t)).card * (P.layout t).period ≤ 3*M*A := by
  have hh := (card_le_card (rows_box (t := t) hA hM)).trans card_image_le
  rw [card_product,card_range,card_range] at hh
  let q := (P.layout t).period
  change _ ≤ (2*A/q+1)*M at hh
  calc _ ≤ ((2*A/q+1)*M)*q := Nat.mul_le_mul_right q hh
       _ = M*((2*A/q)*q+q) := by ring
       _ ≤ M*(3*A) := Nat.mul_le_mul_left _ (by have := Nat.div_mul_le_self (2*A) q; change q ≤ A at hq; omega)
       _ = _ := by ring

/-- Summing over all old macros in each era. No paired max-period/min-age estimate,
no independent-row assumption, and no exposure bound supplied by an oracle. -/
theorem sum_oldFactor {S : Finset ℕ} {H M : ℕ} (hH : ∀ a ∈ S, a < H) (hT : ∀ a ∈ S, P.era a ∈ T)
    (hM : ∀ a ∈ S, TagOK P M a) (hq : ∀ a ∈ S, (P.layout (P.era a)).period ≤ a) :
    ∑ d ∈ lefts P S, oldFactor P d ≤ (T.card:ℝ) * (4*M*√(H:ℝ)) := by
  have hT' (d : Address) (hd : d ∈ lefts P S) : d.1 ∈ T := by
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd; exact hT a ha
  rw [← sum_fiberwise_of_maps_to hT' (oldFactor P)]
  apply (sum_le_sum (g := fun _ ↦ 4*(M:ℝ)*√(H:ℝ)) _).trans_eq (by simp)
  intro t _
  by_cases he : ((lefts P S).filter (fun d ↦ d.1 = t)).Nonempty
  · let q := (P.layout t).period
    let L := H/q+1
    obtain ⟨d,hd⟩ := he
    obtain ⟨hd,ht⟩ := mem_filter.mp hd
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hd
    have hqH : q ≤ H := by change P.era a = t at ht; simpa only [q,← ht] using (hq a ha).trans (hH a ha).le
    have hLq : L*q ≤ 2*H := by dsimp only [L]; rw [add_mul,one_mul]; have := Nat.div_mul_le_self H q; omega
    have hroot : rootQ P t * √(L:ℝ) ≤ 2*√(H:ℝ) := by
      apply (sq_le_sq₀ (mul_nonneg (rootQ_pos ..).le (sqrt_nonneg _)) (by positivity)).mp
      rw [mul_pow,rootQ_sq,sq_sqrt (Nat.cast_nonneg _),mul_pow,sq_sqrt (Nat.cast_nonneg _)]
      change (q:ℝ)*L ≤ _
      have h' : (L:ℝ)*q ≤ 2*H := by exact_mod_cast hLq
      nlinarith only [h',Nat.cast_nonneg (α := ℝ) H]
    apply (sum_le_sum_of_subset_of_nonneg (rows_box (t := t) hH hM) (fun _ _ _ ↦ oldFactor_nonneg ..)).trans
    rw [sum_image (Prod.mk_right_injective t).injOn,sum_product]
    change (∑ j ∈ range L, ∑ _ ∈ range M, (rootQ P t / √((j:ℝ)+1))) ≤ _
    simp only [sum_const,card_range,nsmul_eq_mul]
    calc _ = ((M:ℝ)*rootQ P t) * ∑ j ∈ range L, (1:ℝ)/√((j:ℝ)+1) := by rw [mul_sum]; apply sum_congr rfl; intros; ring
         _ ≤ ((M:ℝ)*rootQ P t) * (2*√(L:ℝ)) := mul_le_mul_of_nonneg_left (sum_sqrt_inv L) (mul_nonneg (Nat.cast_nonneg _) (rootQ_pos ..).le)
         _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg (α := ℝ) M)]
  · rw [not_nonempty_iff_eq_empty.mp he,sum_empty]; positivity
end E66Medium
