import Submission.E66PaidRows
import Submission.E66Medium

/-! # Paid physical cells on the near and medium windows

The same close deletion is used on both windows. Positivity of its loss is paid even
when the site set is empty: the quarter endpoint itself lies in the paid window.
-/
noncomputable section
namespace E66PaidMedium
open E66Layout E66Layout.SitePlan E66Calendar E66PhysicalPay E66Incidence E66RowLocal
open E66Near E66NearCaps E66Medium Filter

variable {P : SitePlan} {C : Shape} {f : Bill}

/-- We charge twelve actual wrappers, not twelve copies of the larger raw count. -/
def loss (f : Bill) (k : ℕ) : ℕ := (f.u k)^12

private theorem quarter_window (k : ℕ) : Window k (2^(k/4)) :=
  ⟨le_rfl, Nat.pow_lt_pow_right (by decide) (by omega)⟩

private theorem site_price (sched : P.layout = C.layout) (priced : P = P.withModelPrices)
    {k x : ℕ} (hx : AtSite P C f k x) : PriceBound P (P.era x) (P.idx (P.era x) x) := by
  apply Eq.mpr (congrArg (fun Q => PriceBound Q (P.era x) (P.idx (P.era x) x)) priced)
  exact model_priceBound (sched ▸ C.layout_regular _) (fun e he => (hx.primes e he).2) _

/-- Build the three actual cell fields from the grid and its bill. Only the locations
and the close/few test vary between applications of this lemma. -/
private theorem close_cells (g : Grid P) (pay : Paid P C f) (sched : P.layout = C.layout)
    (priced : P = P.withModelPrices) (active : ∀ t, firstLinks (P.layout t) 32 ⊆ P.active t)
    (mono : Monotone P.era) {k n : ℕ} {S : Finset ℕ} (hi : n < 2^(k+1))
    (sites : ∀ x, Window k x → AtSite P C f k x)
    (loc : ∀ a ∈ S, 2^(k/4) ≤ a ∧ a < n-a ∧ Policy.few P.layout (P.era a) (P.era (n-a))) :
    Cells P n S (Policy.closeDel P.layout) (f.m k) (f.b k) (loss f k) := by
  have xy (a : ℕ) (ha : a ∈ S) : AtSite P C f k a ∧ AtSite P C f k (n-a) := by
    obtain ⟨lo,lt',_⟩ := loc a ha
    have hy := (Nat.sub_le n a).trans_lt hi
    exact ⟨sites _ ⟨lo,lt'.trans hy⟩, sites _ ⟨lo.trans lt'.le,hy⟩⟩
  have pos := (sites _ (quarter_window k)).pos
  refine ⟨⟨?_,?_,?_,?_⟩,?_,all_units g S _⟩
  · exact_mod_cast (pow_pos pos 12 : 0 < (f.u k)^12)
  · intro a ha
    obtain ⟨hx,hy⟩ := xy a ha
    exact ⟨⟨pay.tag_pos _,hx.tag⟩,⟨pay.tag_pos _,hy.tag⟩⟩
  · intro a ha
    obtain ⟨hx,hy⟩ := xy a ha
    exact ⟨site_price sched priced hx,site_price sched priced hy⟩
  · intro a ha
    obtain ⟨hx,hy⟩ := xy a ha
    obtain ⟨_,lt',h⟩ := loc a ha
    simpa only [loss,Nat.cast_pow,SitePlan.addr,SitePlan.addrAt] using
      (nativeAt g pay sched hx hy).close_tested sched (mono lt'.le) h (active _)
  · apply cap_sparse (fun a ha => ((loc a ha).2.1.le.trans (Nat.sub_le n a)))
    intro a ha
    obtain ⟨hx,hy⟩ := xy a ha
    exact ⟨f.u k,(nativeAt g pay sched hx hy).close sched (mono (loc a ha).2.1.le),hx.raw⟩

/-- The buffer gives enough room for the quarter prefix without a second clock bound. -/
private theorem quarter_le_start {k : ℕ} (hc : NearDyad P k) : 2^(k/4) ≤ nearStart k := by
  have hu : nearStart k < 2^(k+1) := Nat.pow_lt_pow_right (by decide) (show k-depth k < k+1 by omega)
  have hb := hc.buffer _ le_rfl hu
  have h : 2^(depth k) ≤ 2^(k-depth k) :=
    (Nat.le_mul_of_pos_right _ (P.layout _).period_pos).trans hb
  have hd := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-- Actual full-leftnear cells; the menu bounds the separation of the two represented
ordered eras, even if one of the menu entries is absent. -/
theorem near_cells (g : Grid P) (pay : Paid P C f) (sched : P.layout = C.layout)
    (priced : P = P.withModelPrices) (active : ∀ t, firstLinks (P.layout t) 32 ⊆ P.active t)
    (mono : Monotone P.era) {k n : ℕ} (hc : NearDyad P k) (hi : n < 2^(k+1))
    (sites : ∀ x, Window k x → AtSite P C f k x) :
    Cells P n (leftnear P n k nearStart) (Policy.closeDel P.layout) (f.m k) (f.b k) (loss f k) := by
  apply close_cells g pay sched priced active mono hi sites
  intro a ha
  have hl : nearStart k ≤ a := (Finset.mem_Ico.mp ha).1
  have ho := leftnear_ordered ha
  have hy := (Nat.sub_le n a).trans_lt hi
  have h0 := hc.menu a hl (ho.trans hy)
  have h1 := hc.menu (n-a) (hl.trans ho.le) hy
  exact ⟨(quarter_le_start hc).trans hl,ho,sched ▸ Policy.near_few C (mono ho.le) (by omega)⟩

/-- Medium membership itself supplies the close test; the reflected site is paid by
order, so the old prefix is never queried for prices. -/
theorem medium_cells (g : Grid P) (pay : Paid P C f) (sched : P.layout = C.layout)
    (priced : P = P.withModelPrices) (active : ∀ t, firstLinks (P.layout t) 32 ⊆ P.active t)
    (mono : Monotone P.era) {k n : ℕ} (hi : n < 2^(k+1))
    (sites : ∀ x, Window k x → AtSite P C f k x) :
    Cells P n (medium P n k (Policy.few P.layout)) (Policy.closeDel P.layout) (f.m k) (f.b k) (loss f k) := by
  apply close_cells g pay sched priced active mono hi sites
  intro a ha
  have h := mem_medium.mp ha
  exact ⟨h.1,ordered (medium_sub _ _ _ _ ha),h.2.2.2⟩

end E66PaidMedium
