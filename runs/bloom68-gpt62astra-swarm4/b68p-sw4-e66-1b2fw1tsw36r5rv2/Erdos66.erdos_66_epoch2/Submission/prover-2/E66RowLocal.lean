import Submission.E66Incidence

/-! # Local incidence at actual row addresses

The counting chart is selected at the pair of epochs. Its arithmetical checks are
only on the chosen reference width and the two physical rows. For a whole fixed old
address, group by the *actual* right macro and low tag. Reflection of one old macro
visits at most two new macros, even when the cuts are not synchronized.
-/
noncomputable section
namespace E66RowLocal
open E66Layout E66PhysicalGraph E66Incidence

/-- A native counting grid with a paid wrapper at its reference width. This is placement
data, not a bound on a set of sites. In the `above` case no two-row cycle test is needed. -/
inductive Frame (P : SitePlan) (s t U : ℕ) : Prop where
  | matched {w : ℕ} (pos : 0 < w) (grid : Overlay (P.layout s) (P.layout t) w)
      (wrap : wrappers P w ≤ U)
  | above {w d : ℕ} (incoming : Incoming (P.layout t) w d) (wrap : wrappers P w ≤ U)
      (leftReg : (P.layout s).Regular) (rightReg : (P.layout t).Regular)
      (sep : 2*(P.layout s).half ≤ (P.layout t).half) (width : ∀ e ∈ (P.layout s).links, e.bits ≤ w)

def bound (P : SitePlan) (s U : ℕ) : ℕ := (2*U)^(26*(P.layout s).links.card+1)

theorem Frame.fixed_le {P : SitePlan} {o r : Row} {v U : ℕ} {del : Finset Link}
    (frame : Frame P o.t r.t U) (hU : 0 < U) (hd : Erasable (P.layout o.t) (P.layout r.t) del)
    (native : NativeBounds P o r U) (prod : Products P o r) :
    (fixed P o r v del).candidates.ncard ≤ bound P o.t U := by
  cases frame with
  | @matched w hw D wrap =>
    rw [grid_independent P o r v w (2*D.a)]
    exact (D.count v del hU wrap hd native prod).trans (Nat.pow_le_pow_right (by omega)
      (by have := D.size_le_links hw; change 26*D.a+1 ≤ 26*(P.layout o.t).links.card+1; omega))
  | @above w d H wrap reg reg' sep width =>
    rw [grid_independent P o r v w (min (2*(P.layout o.t).links.card) H.b)]
    exact (above_count H v del hU wrap native reg reg' sep width).trans (Nat.pow_le_pow_right (by omega)
      (by omega))

/-- Concrete finite subsets of a single physical two-address comparison. -/
theorem card_cell {P : SitePlan} {o r : Row} {v U : ℕ} {del : Finset Link} {S : Finset ℕ}
    (frame : Frame P o.t r.t U) (hU : 0 < U) (hd : Erasable (P.layout o.t) (P.layout r.t) del)
    (native : NativeBounds P o r U) (prod : Products P o r)
    (sites : ∀ a ∈ S, (fixed P o r v del).Pass a) : S.card ≤ bound P o.t U := by
  have h := Set.ncard_le_ncard (show (S : Set ℕ) ⊆ (fixed P o r v del).candidates from sites)
    (fixed P o r v del).candidates_finite
  rw [Set.ncard_coe_finset] at h
  exact h.trans (frame.fixed_le hU hd native prod)

/-- Absolute new macro indices visited after reflecting a single old macro. The
predecessor is truncated at zero; this may reduce the cardinality to one. -/
def macros (L R : Layout) (q n : ℕ) : Finset ℕ :=
  let b := (n-q*L.period)/R.period
  {b-1,b}

theorem card_macros (L R : Layout) (q n : ℕ) : (macros L R q n).card ≤ 2 := by
  exact Finset.card_le_two

theorem mem_macros {L R : Layout} {a n q : ℕ} (hQ : L.period ≤ R.period)
    (idx : L.macroIdx a = q) : R.macroIdx (n-a) ∈ macros L R q n := by
  change a / L.period = q at idx
  have lo := (Nat.le_div_iff_mul_le L.period_pos).mp idx.ge
  have hi := (Nat.div_lt_iff_lt_mul L.period_pos).mp (Nat.lt_succ_of_le idx.le)
  rw [Nat.succ_mul] at hi
  have lower : (n-a)/R.period ≤ (n-q*L.period)/R.period := Nat.div_le_div_right (by omega)
  have upper : (n-q*L.period)/R.period ≤ (n-a)/R.period+1 := calc
    _ ≤ (n-a+R.period)/R.period := Nat.div_le_div_right (by omega)
    _ = _ := Nat.add_div_right _ R.period_pos
  simp only [Layout.macroIdx,macros,Finset.mem_insert,Finset.mem_singleton]
  change ((n-a)/R.period = (n-q*L.period)/R.period - 1 ∨ (n-a)/R.period = (n-q*L.period)/R.period)
  exact (show ∀ i j : ℕ, i ≤ j → j ≤ i+1 → i = j-1 ∨ i=j by omega) _ _ lower upper

/-- Right physical row at the given era, read from an ordinary point. -/
def rightRow (P : SitePlan) (τ : Shift) (t b : ℕ) : Row :=
  ⟨t,P.idx t b,P.tag t b,τ⟩

/-- A whole fixed old macro/tag at one specified right era. Only the tags and at
most two right macros are enumerated. Native inputs are checked on *realized* right
addresses. `o.τ` and `τ` are arbitrary, unrelated tables. -/
theorem card_row_reduced {P : SitePlan} {o : Row} {τ : Shift} {t v U m : ℕ} {del : Finset Link} {S : Finset ℕ}
    (hQ : (P.layout o.t).period ≤ (P.layout t).period) (htag : 0 < P.tagMod t)
    (hm : 0 < m) (oldDvd : m ∣ P.tagMod o.t) (newDvd : m ∣ P.tagMod t)
    (frame : Frame P o.t t U) (hU : 0 < U) (hd : Erasable (P.layout o.t) (P.layout t) del)
    (arith : ∀ a ∈ S, NativeBounds P o (rightRow P τ t (v-a)) U ∧ Products P o (rightRow P τ t (v-a)))
    (sites : ∀ a ∈ S, a ≤ v ∧ o.atAddr P a ∧ o.tests P ((P.layout o.t).links \ del) a ∧ P.allowedAt τ t (v-a)) :
    S.card ≤ 2 * (P.tagMod t / m) * bound P o.t U := by
  classical
  let f (a : ℕ) := (P.idx t (v-a), P.tag t (v-a) / m)
  let menu := (macros (P.layout o.t) (P.layout t) o.q v) ×ˢ (Finset.range (P.tagMod t / m))
  have cover : ∀ a ∈ S, f a ∈ menu := by
    intro a ha
    apply Finset.mem_product.mpr; refine ⟨mem_macros hQ (sites a ha).2.1.1,Finset.mem_range.mpr ?_⟩
    apply (Nat.div_lt_iff_lt_mul hm).mpr
    rw [Nat.div_mul_cancel newDvd]; exact Nat.mod_lt _ htag
  have fibers (k : ℕ × ℕ) (_ : k ∈ menu) : (S.filter fun a => f a = k).card ≤ bound P o.t U := by
    by_cases h : (S.filter fun a => f a = k).Nonempty
    · obtain ⟨b,hb⟩ := h
      obtain ⟨hb,eq⟩ := Finset.mem_filter.mp hb
      have ar := arith b hb
      apply card_cell (r := rightRow P τ t (v-b)) (v := v) frame hU hd ar.1 ar.2
      intro a ha
      obtain ⟨ha,eq'⟩ := Finset.mem_filter.mp ha
      obtain ⟨le,ao,keep,newp⟩ := sites a ha
      have eql := eq'.trans eq.symm
      have oldeq : a ≡ b [MOD P.tagMod o.t] := ao.2.trans (sites b hb).2.1.2.symm
      have neweq : (v-a) ≡ (v-b) [MOD m] := (oldeq.of_dvd oldDvd).sub_left le (sites b hb).1
      have rem : P.tag t (v-a) % m = P.tag t (v-b) % m := by
        simp only [SitePlan.tag,Nat.mod_mod_of_dvd _ newDvd]; exact neweq
      have quot : P.tag t (v-a)/m = P.tag t (v-b)/m := congrArg Prod.snd eql
      have tag := congrArg₂ (fun j q : ℕ => j + m*q) rem quot
      rw [Nat.mod_add_div,Nat.mod_add_div] at tag
      exact ⟨le,ao,⟨congrArg Prod.fst eql,tag⟩,keep,newp⟩
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have count := Finset.card_le_mul_card_image_of_maps_to cover (bound P o.t U) fibers
  rw [Finset.card_product,Finset.card_range] at count
  exact count.trans (by rw [mul_comm (bound P o.t U)]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (card_macros ..)))

/-- A whole fixed old macro/tag at one specified right era. Only the tags and at
most two right macros are enumerated. Native inputs are checked on *realized* right
addresses. `o.τ` and `τ` are arbitrary, unrelated tables. -/
theorem card_row {P : SitePlan} {o : Row} {τ : Shift} {t v U : ℕ} {del : Finset Link} {S : Finset ℕ}
    (hQ : (P.layout o.t).period ≤ (P.layout t).period) (htag : 0 < P.tagMod t)
    (frame : Frame P o.t t U) (hU : 0 < U) (hd : Erasable (P.layout o.t) (P.layout t) del)
    (arith : ∀ a ∈ S, NativeBounds P o (rightRow P τ t (v-a)) U ∧ Products P o (rightRow P τ t (v-a)))
    (sites : ∀ a ∈ S, a ≤ v ∧ o.atAddr P a ∧ o.tests P ((P.layout o.t).links \ del) a ∧ P.allowedAt τ t (v-a)) :
    S.card ≤ 2 * P.tagMod t * bound P o.t U := by
  simpa only [Nat.div_one] using card_row_reduced hQ htag (m := 1) (by decide) (one_dvd _) (one_dvd _)
    frame hU hd arith sites

end E66RowLocal
