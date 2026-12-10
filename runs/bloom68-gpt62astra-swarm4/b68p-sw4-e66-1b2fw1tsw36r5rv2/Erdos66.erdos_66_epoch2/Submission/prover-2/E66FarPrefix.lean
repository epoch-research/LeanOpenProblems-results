import Submission.E66Site

/-!
# Raw far endpoints below a physical cutoff

Only the *larger* endpoint is used. In a window of diameter at most `2^half`
there are at most two high quotients. Each fixes both the macro and all high
slots. Within a tag the prime-field curves allow at most two native roots
per low slot, with guards and incomplete top repeats counted explicitly.
There is no summation over any layout, macro, or row at the smaller endpoint.
-/
noncomputable section
open Finset E66Layout
open scoped Classical
namespace E66Far

/-- Quotient above the entire low half, including bits *above* the macro. -/
def high (L : Layout) (b : ℕ) := b / 2 ^ L.half

theorem macroIdx_eq_of_high_eq {L : Layout} {b c : ℕ} (h : high L b = high L c) :
    L.macroIdx b = L.macroIdx c := by
  unfold Layout.macroIdx Layout.period
  rw [two_mul, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  exact congrArg (· / 2 ^ L.half) h

theorem slot_eq_of_high_eq {L : Layout} {s : Slot} {b c : ℕ} (hs : L.half ≤ s.start)
    (h : high L b = high L c) : s.value b = s.value c := by
  have h' := congrArg (fun z : ℕ ↦ z / 2 ^ (s.start - L.half) % s.radix) h
  simpa only [high, Slot.value, Nat.div_div_eq_div_mul, ← pow_add, Nat.add_sub_of_le hs] using h'

/-- Covering the low bits suffices; uniqueness/disjointness of the slots is not needed here. -/
theorem eq_of_high_xs_eq {L : Layout} (hr : L.Regular) {b c : ℕ} (hh : high L b = high L c)
    (hx : ∀ e ∈ L.links, e.xs.value b = e.xs.value c) : b = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < L.half
  · obtain ⟨s, ⟨hs, hsi⟩, _⟩ := hr.xpos.2 i (Nat.zero_le _) hi
    obtain ⟨e, he, hes⟩ := mem_image.mp hs
    have hval : s.value b = s.value c := hes ▸ hx e he
    rcases hsi with ⟨h₁,h₂⟩
    change i < s.start + s.bits at h₂
    have h₃ : i - s.start < s.bits := by omega
    simpa only [Slot.value, Slot.radix, Nat.testBit_mod_two_pow, decide_eq_true h₃, Bool.true_and,
      Nat.testBit_div_two_pow, Nat.sub_add_cancel h₁] using
      congrArg (fun z : ℕ ↦ z.testBit (i - s.start)) hval
  · have h₁ : L.half ≤ i := Nat.le_of_not_gt hi
    simpa only [high, Nat.testBit_div_two_pow, Nat.sub_add_cancel h₁] using
      congrArg (fun z : ℕ ↦ z.testBit (i - L.half)) hh

/-- Raw lift bound per *native root*. `+1` allows an incomplete top repeat. -/
def wraps (W h p : ℕ) := h * (W / (h*p) + 1)

private def rawRoots (W h p : ℕ) (x₀ : ZMod p) : Finset ℕ :=
  (range W).filter fun z ↦ ((E66Slot.data h p z : ℕ) : ZMod p)^2 = x₀^2

private theorem eq_of_pad_data_coarse {h p z z' : ℕ} (hh : E66Slot.pad h z = E66Slot.pad h z')
    (hd : E66Slot.data h p z = E66Slot.data h p z') (hc : E66Slot.coarse h p z = E66Slot.coarse h p z') :
    z = z' := by
  have hr : z % (h*p) = z' % (h*p) := by
    simpa only [Nat.mod_mul, E66Slot.pad, E66Slot.data, hh, hd] using
      congrArg₂ (fun x y : ℕ ↦ x + h*y) hh hd
  calc
    z = z % (h*p) + (h*p) * (z / (h*p)) := (Nat.mod_add_div ..).symm
    _ = z' % (h*p) + (h*p) * (z' / (h*p)) := by rw [hr]; exact congrArg (_ + (h*p) * ·) hc
    _ = z' := Nat.mod_add_div ..

private theorem card_rawRoots (W h p : ℕ) (hh : 0 < h) (hp : p.Prime) (x₀ : ZMod p) :
    (rawRoots W h p x₀).card ≤ 2 * wraps W h p := by
  let : Fact p.Prime := ⟨hp⟩
  let C := ({x₀, -x₀} : Finset (ZMod p)) ×ˢ (range h ×ˢ range (W/(h*p)+1))
  let f (z : ℕ) : ZMod p × ℕ × ℕ := (E66Slot.data h p z, E66Slot.pad h z, E66Slot.coarse h p z)
  have hb : (rawRoots W h p x₀).card ≤ C.card := by
    apply card_le_card_of_injOn f
    · intro z hz
      obtain ⟨hz,hr⟩ := mem_filter.mp hz
      rcases (sq_eq_sq_iff_eq_or_eq_neg.mp hr) with hl | hl <;>
        exact mem_product.mpr ⟨by simp [f,hl], mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt z hh),
          mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.mp hz).le))⟩⟩
    · intro z _ z' _ hf
      have he : ((E66Slot.data h p z : ℕ) : ZMod p) = E66Slot.data h p z' := congrArg Prod.fst hf
      have hd := congrArg ZMod.val he
      change ((E66Slot.data h p z : ℕ) : ZMod p).val = ((E66Slot.data h p z' : ℕ) : ZMod p).val at hd
      have hz₀ : E66Slot.data h p z < p := Nat.mod_lt _ hp.pos
      have hz₁ : E66Slot.data h p z' < p := Nat.mod_lt _ hp.pos
      rw [ZMod.val_natCast_of_lt hz₀, ZMod.val_natCast_of_lt hz₁] at hd
      exact eq_of_pad_data_coarse (congrArg (fun c ↦ c.2.1) hf) hd (congrArg (fun c ↦ c.2.2) hf)
  refine hb.trans ?_
  simp only [C, card_product, card_range, wraps]
  exact Nat.mul_le_mul_right _ (card_insert_le .. |>.trans (by simp))

/-- Two branches per physical link, including *only low-slot* guard/repeat lifts. -/
def inverseCap (P : SitePlan) (t : ℕ) : ℕ :=
  ∏ e ∈ (P.layout t).links, 2 * wraps e.xs.radix (P.guard e.bits) (P.prime e.bits)

/-- A uniform raw lift bound per link implies the usual product-cap estimate. -/
theorem inverseCap_le_pow (P : SitePlan) (t C : ℕ) (hC : ∀ e ∈ (P.layout t).links,
    2 * wraps e.xs.radix (P.guard e.bits) (P.prime e.bits) ≤ C) :
    inverseCap P t ≤ C ^ (P.layout t).links.card := by
  simpa only [inverseCap,prod_const] using prod_le_prod' hC

/-- Within one high block and tag, an arbitrary finite subset of allowed sites is bounded.
No unit, positivity of the denominator, or nonzero discriminant is required. -/
theorem card_of_high_tag (P : SitePlan) (τ : Shift) (t q i : ℕ) (S : Finset ℕ)
    (hr : (P.layout t).Regular)
    (hS : ∀ b ∈ S, high (P.layout t) b = q ∧ P.tag t b = i ∧ P.allowedAt τ t b) :
    S.card ≤ inverseCap P t := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨c,hc⟩
  · simp
  let L := P.layout t
  let C (e : L.links) := rawRoots e.1.xs.radix (P.guard e.1.bits) (P.prime e.1.bits)
    (P.dat e.1.xs c)
  let read (b : ℕ) (e : L.links) := e.1.xs.value b
  have hread : S.card ≤ (Fintype.piFinset C).card := by
    apply card_le_card_of_injOn read
    · intro b hb
      apply Fintype.mem_piFinset.mpr
      intro e
      have hh := (hS b hb).1.trans (hS c hc).1.symm
      have hi := (hS b hb).2.1.trans (hS c hc).2.1.symm
      have hj : P.idx t b = P.idx t c := macroIdx_eq_of_high_eq hh
      have hs := (hr.ypos.1 e.val.ys (mem_image.mpr ⟨e.val,e.property,rfl⟩)).2.1
      have hy : P.dat e.val.ys b = P.dat e.val.ys c := congrArg (E66Slot.data _ _) (slot_eq_of_high_eq hs hh)
      have hbc := (hS b hb).2.2 e.val e.property
      have hcc := (hS c hc).2.2 e.val e.property
      unfold SitePlan.curve at hbc hcc
      rw [hi,hj,hy] at hbc
      let : Fact (P.prime e.val.bits).Prime := ⟨P.isPrime _⟩
      have he := (ZMod.natCast_eq_natCast_iff ..).2 (hbc.symm.trans hcc)
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, add_left_inj] at he
      exact mem_filter.mpr ⟨mem_range.mpr (Slot.value_lt ..), he⟩
    · intro b hb z hz h
      exact eq_of_high_xs_eq hr ((hS b hb).1.trans (hS z hz).1.symm) fun e he ↦ congrFun h ⟨e,he⟩
  rw [Fintype.card_piFinset] at hread
  unfold inverseCap
  rw [← prod_coe_sort]
  exact hread.trans (prod_le_prod' fun e _ ↦ card_rawRoots _ _ _ (P.guard_pos _) (P.isPrime _) _)

/-- One closed interval of diameter `A ≤ 2^half` meets at most TWO high blocks, not
necessarily one. Its endpoints need not be aligned. -/
theorem card_window (P : SitePlan) (τ : Shift) (t z A : ℕ) (S : Finset ℕ)
    (hr : (P.layout t).Regular) (hm : 0 < P.tagMod t) (hA : A ≤ 2^(P.layout t).half)
    (hS : ∀ b ∈ S, z ≤ b ∧ b ≤ z + A ∧ P.allowedAt τ t b) :
    S.card ≤ 2 * P.tagMod t * inverseCap P t := by
  let L := P.layout t
  let q := high L z
  let T := ({q,q+1} : Finset ℕ) ×ˢ range (P.tagMod t)
  let f (b : ℕ) := (high L b, P.tag t b)
  have maps (b : ℕ) (hb : b ∈ S) : f b ∈ T := by
    obtain ⟨h₁,h₂,_⟩ := hS b hb
    have hq₁ : q ≤ high L b := Nat.div_le_div_right h₁
    have hq₂ : high L b ≤ q+1 := by
      change b / 2^L.half ≤ z / 2^L.half + 1
      rw [← Nat.add_div_right z (Nat.two_pow_pos _)]
      exact Nat.div_le_div_right (h₂.trans (Nat.add_le_add_left hA _))
    exact mem_product.mpr ⟨by simp only [f, mem_insert, mem_singleton]; omega,
      mem_range.mpr (Nat.mod_lt b hm)⟩
  have H := card_le_mul_card_image_of_maps_to maps (inverseCap P t) (by
    intro qi _
    apply card_of_high_tag P τ t qi.1 qi.2 _ hr
    intro b hb
    rcases mem_filter.mp hb with ⟨hb,he⟩
    exact ⟨congrArg Prod.fst he, congrArg Prod.snd he, (hS b hb).2.2⟩)
  simpa only [T, card_product, card_range, card_pair (by omega : q ≠ q+1), mul_comm (inverseCap P t)] using H

/-- Explicit short-prefix budget; applies also when the right window crosses epoch or macro
boundaries. The era menu only has to cover the represented right sites. -/
def prefixCap (P : SitePlan) (T : Finset ℕ) := ∑ t ∈ T, 2 * P.tagMod t * inverseCap P t

theorem prefixCap_mono (P : SitePlan) {U T : Finset ℕ} (h : U ⊆ T) : prefixCap P U ≤ prefixCap P T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ ↦ Nat.zero_le _)

def fitMenu (P : SitePlan) (A : ℕ) (T : Finset ℕ) := T.filter (fun t ↦ A ≤ 2^(P.layout t).half)

/-- A calendar may return two era ids, only ONE of which is represented. Use this
filtered menu so no bound on the half-size of the nonoccurring id is needed. -/
theorem fitMenu_spec (P : SitePlan) (n A : ℕ) (T : Finset ℕ)
    (ht : ∀ b, n/2 ≤ b → b ≤ n → P.era b ∈ T ∧ A ≤ 2^(P.layout (P.era b)).half) :
    (∀ t ∈ fitMenu P A T, A ≤ 2^(P.layout t).half) ∧
    (∀ a ≤ A, a < n-a → P.era (n-a) ∈ fitMenu P A T) := by
  refine ⟨fun _ h ↦ (mem_filter.mp h).2, fun a _ ha ↦ mem_filter.mpr (ht (n-a) (by omega) (Nat.sub_le ..))⟩

theorem card_prefix (P : SitePlan) (τ : Shift) (n A : ℕ) (T S : Finset ℕ)
    (hR : ∀ t ∈ T, (P.layout t).Regular) (hm : ∀ t ∈ T, 0 < P.tagMod t)
    (hA : ∀ t ∈ T, A ≤ 2^(P.layout t).half)
    (hS : ∀ a ∈ S, a ≤ n ∧ a ≤ A ∧ P.era (n-a) ∈ T ∧ n-a ∈ P.carrier τ) :
    S.card ≤ prefixCap P T := by
  let B := S.image (n-·)
  have he : B.card = S.card := card_image_of_injOn (by
    intro a ha b hb h
    have := (hS a ha).1
    have := (hS b hb).1
    dsimp at h
    omega)
  rw [← he, prefixCap, card_eq_sum_card_fiberwise (s := B) (t := T) (f := P.era) (by
    intro b hb
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    exact (hS a ha).2.2.1)]
  apply sum_le_sum
  intro t ht
  apply card_window P τ t (n-A) A _ (hR t ht) (hm t ht) (hA t ht)
  intro b hb
  obtain ⟨hb,het⟩ := mem_filter.mp hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  obtain ⟨ha',haA,_,hallow⟩ := hS a ha
  exact ⟨by omega, by omega, het ▸ hallow⟩

/-- Literal `Host.pool` adapter. Order by the smaller site, as in the certificate. -/
theorem card_pool_prefix (P : SitePlan) (τ : Shift) (n A : ℕ) (T : Finset ℕ)
    (hR : ∀ t ∈ T, (P.layout t).Regular) (hm : ∀ t ∈ T, 0 < P.tagMod t)
    (hA : ∀ t ∈ T, A ≤ 2^(P.layout t).half)
    (hT : ∀ a ≤ A, a < n-a → P.era (n-a) ∈ T) :
    (((P.host τ).pool n).filter (· ≤ A)).card ≤ prefixCap P T := by
  apply card_prefix P τ n A T _ hR hm hA
  intro a ha
  obtain ⟨ha,haA⟩ := mem_filter.mp ha
  rcases mem_filter.mp ha with ⟨h, ho, _, hb⟩
  exact ⟨by simpa using mem_range.mp h, haA, hT a haA ho, hb⟩

/-- Direct form for a calendar's right menu statement on `n/2 ≤ b ≤ n`. -/
theorem card_pool_prefix_of_menu (P : SitePlan) (τ : Shift) (n A : ℕ) (T : Finset ℕ)
    (hR : ∀ t ∈ T, (P.layout t).Regular) (hm : ∀ t ∈ T, 0 < P.tagMod t)
    (ht : ∀ b, n/2 ≤ b → b ≤ n → P.era b ∈ T ∧ A ≤ 2^(P.layout (P.era b)).half) :
    (((P.host τ).pool n).filter (· ≤ A)).card ≤ prefixCap P T := by
  obtain ⟨hA,hT⟩ := fitMenu_spec P n A T ht
  have hsub : fitMenu P A T ⊆ T := filter_subset ..
  exact (card_pool_prefix P τ n A _ (fun t h ↦ hR t (hsub h)) (fun t h ↦ hm t (hsub h)) hA hT).trans
    (prefixCap_mono P hsub)

end E66Far
