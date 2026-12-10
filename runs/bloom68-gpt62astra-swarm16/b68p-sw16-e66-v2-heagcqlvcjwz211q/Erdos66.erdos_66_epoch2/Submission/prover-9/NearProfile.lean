import Submission.Window
import Submission.DigitProfile

/-!
# Near-target equivalence for raw mixed-radix fibers

A shared core `[L,U)` works for all contexts under consideration. Store the two
exteriors and the small conditional mark tables of its digits. Equality of summaries
preserves every realized ordered edge weight, including zero weights and multiplicities,
even for different operand windows and arbitrary raw choices on both seams.
-/

namespace Erdos66.NearProfile

open Finset Window Carry DigitProfile Layer TagPort
noncomputable section

/-- Entire finite code space for targets at most `M`. -/
abbrev Signature (b : Radix) (D : ℕ → Family) (L U M : ℕ) :=
  Fin (b.period L) × Fin (M/b.period U + 1) × ((i : Fin (U-L)) → Code (D (L+i)))

/-- Outside `n ≤ M` the high exterior can be truncated arbitrarily. -/
def signature (b : Radix) (D : ℕ → Family) (P : ℕ → Port) (L U M n : ℕ) : Signature b D L U M :=
  (⟨n%b.period L, Nat.mod_lt _ (b.width_pos ..)⟩,Fin.ofNat _ (n/b.period U),
      fun i ↦ code (D (L+i)) (P (L+i)) (n%b.period L) (b.digit n (L+i)))

lemma signature_iff (b : Radix) (D : ℕ → Family) (P : ℕ → Port) (L U M : ℕ) {n m : ℕ}
    (hn : n ≤ M) (hm : m ≤ M) : signature b D P L U M n = signature b D P L U M m ↔
    n%b.period L=m%b.period L ∧ n/b.period U=m/b.period U ∧
    ∀ j, L ≤ j → j < U → code (D j) (P j) (n%b.period L) (b.digit n j) =
        code (D j) (P j) (m%b.period L) (b.digit m j) := by
  have hn' : n/b.period U < M/b.period U+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hn)
  have hm' : m/b.period U < M/b.period U+1 := Nat.lt_succ_of_le (Nat.div_le_div_right hm)
  simp only [signature,Prod.mk.injEq,Fin.ext_iff,Fin.val_ofNat,Nat.mod_eq_of_lt hn',Nat.mod_eq_of_lt hm']
  constructor
  · rintro ⟨hl,hh,h⟩
    refine ⟨hl,hh,fun j hj hj' ↦ ?_⟩
    let i : Fin (U-L) := ⟨j-L, by omega⟩
    have hj'' : L+(i : ℕ) = j := Nat.add_sub_of_le hj
    exact Eq.mp (congrArg (fun a ↦ code (D a) (P a) (n%b.period L) (b.digit n a) =
      code (D a) (P a) (m%b.period L) (b.digit m a)) hj'') (congrFun h i)
  · rintro ⟨hl,hh,h⟩
    refine ⟨hl,hh, funext fun i ↦ h _ (by omega) (by have := i.isLt; omega)⟩

/-- Exact entropy, including both exteriors. -/
lemma log_card_signature (b : Radix) (D : ℕ → Family) (L U M : ℕ) :
    Real.log (Fintype.card (Signature b D L U M)) = Real.log (b.period L) +
    Real.log ((M / b.period U + 1 : ℕ):ℝ) +
    ∑ i : Fin (U-L), 64*((D (L+i)).t:ℝ)*Real.log (((D (L+i)).K:ℝ)^2+1) := by
  have hpos : 0 < b.period L := b.width_pos ..
  have hs : Fintype.card (Signature b D L U M) = b.period L * ((M/b.period U+1)*
      ∏ i : Fin (U-L), Fintype.card (Code (D (L+i)))) := by simp only [Signature,Fintype.card_prod,Fintype.card_pi,Fintype.card_fin]
  rw [hs,Nat.cast_mul,Nat.cast_mul,Nat.cast_prod]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_prod (fun _ _ ↦ by positivity)]
  simp_rw [log_card_code]
  ring

/-- Sum the per-layer profile budgets against the actual log width of the common core. -/
lemma log_card_signature_le (b : Radix) (D : ℕ → Family) (L U M : ℕ) (δ : ℝ)
    (h : ∀ j, L≤j → j<U → 64*((D j).t:ℝ)*Real.log (((D j).K:ℝ)^2+1) ≤ δ*Real.log (b.base j)) :
    Real.log (Fintype.card (Signature b D L U M)) ≤ Real.log (b.period L) +
      Real.log ((M / b.period U + 1 : ℕ):ℝ) + δ*Real.log (b.width L (U-L)) := by
  rw [log_card_signature,Radix.width,Nat.cast_prod,Real.log_prod (fun j _ ↦ by exact_mod_cast (b.pos (L+j)).ne'),mul_sum]
  apply add_le_add_right
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ 64*((D (L+i)).t:ℝ)*Real.log (((D (L+i)).K:ℝ)^2+1))]
  apply sum_le_sum
  intro j hj
  exact h _ (by omega) (by have := mem_range.mp hj; omega)

private lemma period_dvd (b : Radix) {i j : ℕ} (h : i ≤ j) : b.period i ∣ b.period j := by
  exact ⟨b.width i (j-i), by rw [← b.period_add, Nat.add_sub_of_le h]⟩

private lemma period_succ (b : Radix) (L : ℕ) : b.period (L+1) = b.period L * b.base L := by
  simp [b.period_add,Radix.width]

lemma same_middle {b : Radix} (A B : Table b) (n m L len : ℕ)
    (h : ∀ j, L≤j → j<L+len → kernel (b.base j) (A.digits j) (B.digits j) (b.digit n j) =
      kernel (b.base j) (A.digits j) (B.digits j) (b.digit m j)) :
    ((A.cells B L len (n/b.period L)).map Cell.mat) =
      ((A.cells B L len (m/b.period L)).map Cell.mat) := by
  induction len generalizing L with
  | zero => rfl
  | succ k ih =>
    simp only [Table.cells,List.map_cons,List.cons.injEq,Cell.mat,Nat.div_div_eq_div_mul,← period_succ]
    exact ⟨h L (by omega) (by omega), ih (L+1) (fun j hj hj' ↦ h j (by omega) (by omega))⟩

/-- A raw context `v` that covers this core. Digit masks on the core may vary
arbitrarily with the sampled context; ancient tag ports must be readable at its low end. -/
structure Fits {b : Radix} (D : ℕ → Family) (P : ℕ → Port) (lo len : ℕ → ℕ)
    (T : Raw → Table b) (L U : ℕ) (v : Raw) : Prop where
  low_lt : v.low < b.period (lo v.era)
  lo_le : lo v.era ≤ L
  le_hi : U ≤ lo v.era + len v.era
  port : ∀ j, L≤j → j<U → (P j).place * (P j).rad ∣ b.period (lo v.era)
  cell : ∀ j, L≤j → j<U → ∃ k, (T v).digits j = (D j).cell ((P j).tag (D j).t v.low) k

private lemma tag_mem {b : Radix} {D : ℕ → Family} {P : ℕ → Port} {lo len : ℕ → ℕ} {T : Raw → Table b}
    {L U : ℕ} {v : Raw} (hv : Fits D P lo len T L U v) {j : ℕ} (hj : L≤j) (hj' : j<U)
    {x : ℕ} (hx : x ∈ rawSet lo len T v) : (P j).tag (D j).t x = (P j).tag (D j).t v.low := by
  obtain ⟨hr,_,_⟩ := ((T v).fiber_iff (lo v.era) (len v.era) v.low v.top x hv.low_lt).mp hx
  rw [←hr,Port.tag,Port.tag,(P j).read_mod (hv.port j hj hj')]

/-- Ordered ordinary representation weight on a specific pair of contexts. -/
abbrev weight {b : Radix} (lo len : ℕ → ℕ) (T : Raw → Table b) (v w : Raw) (n : ℕ) : ℕ :=
  kernel 1 (rawSet lo len T v) (rawSet lo len T w) n 0 0

private lemma rep_of_weight {b : Radix} {lo len : ℕ → ℕ} {T : Raw → Table b} {v w : Raw} {n : ℕ}
    (h : weight lo len T v w n ≠ 0) : ∃ x ∈ rawSet lo len T v, ∃ y ∈ rawSet lo len T w, x+y=n := by
  rw [weight,kernel_eq_card,← Nat.pos_iff_ne_zero,card_pos] at h
  obtain ⟨⟨x,y⟩,hp⟩ := h
  obtain ⟨hxy,he⟩ := mem_filter.mp hp
  exact ⟨x,(mem_product.mp hxy).1,y,(mem_product.mp hxy).2,by simpa using he⟩

/-- The concrete compatibility theorem. Equality of profiles implies equality of
actual edge weights for *every* realization. To prove all the local table queries are
indexed by compatible tags, it is enough that one of the two weights is nonzero. -/
theorem weight_eq {b : Radix} (D : ℕ → Family) (P : ℕ → Port) (lo len : ℕ → ℕ) (T : Raw → Table b)
    (err rare : ℕ → ℝ) (v w : Raw) (L U M n m : ℕ) (hLU : L≤U) (hn : n≤M) (hm : m≤M)
    (hbase : ∀ j, L≤j → j<U → b.base j=(D j).p^2)
    (hg : ∀ j, L≤j → j<U → (D j).Good (err j) (rare j))
    (hv : Fits D P lo len T L U v) (hw : Fits D P lo len T L U w)
    (hc : signature b D P L U M n = signature b D P L U M m) :
    weight lo len T v w n = weight lo len T v w m := by
  obtain ⟨hext,hhi,hrows⟩ := (signature_iff b D P L U M hn hm).mp hc
  suffices from_rep : ∀ z : ℕ, z%b.period L=n%b.period L → weight lo len T v w z ≠ 0 →
      weight lo len T v w n = weight lo len T v w m by
    by_cases hn0 : weight lo len T v w n = 0
    · by_cases hm0 : weight lo len T v w m = 0
      · exact hn0.trans hm0.symm
      · exact from_rep m hext.symm hm0
    · exact from_rep n rfl hn0
  intro z hz hrep
  obtain ⟨x,hx,y,hy,hxy⟩ := rep_of_weight hrep
  have hlocal (j : ℕ) (hj : L≤j) (hj' : j<U) :
      kernel (b.base j) ((T v).digits j) ((T w).digits j) (b.digit n j) =
      kernel (b.base j) ((T v).digits j) ((T w).digits j) (b.digit m j) := by
    obtain ⟨k,hk⟩ := hv.cell j hj hj'
    obtain ⟨l,hl⟩ := hw.cell j hj hj'
    rw [hk,hl,hbase j hj hj']
    have hc0 := (P j).exists_mate (D j).t hxy ((hv.port j hj hj').trans (period_dvd b hv.lo_le))
    rw [tag_mem hv hj hj' hx,tag_mem hw hj hj' hy,hz] at hc0
    ext i o
    exact same_trim (D j) (hg j hj hj') (P j) hext (hrows j hj hj') _ _ k l hc0 i o
  have hmid := same_middle (T v) (T w) n m L (U-L) (fun j hj hj' ↦ hlocal j hj (by omega))
  simp only [weight,raw_pair_kernel lo len T v w L U _ hv.lo_le hw.lo_le hLU hv.le_hi hw.le_hi hv.low_lt hw.low_lt,
    hext,hhi,hmid]

end
end Erdos66.NearProfile
