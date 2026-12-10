import FormalConjecturesUtil

/-!
# Parity of balanced rainbow transversals at a single flip

This is a finite counting argument. Its interface `FlipAt` concerns sign arrays only,
not realizations by determinants. Neither the cardinality of `H` nor any nonemptiness
or oddness of the color fibers needs to be assumed.
-/

namespace Erdos104.Ham.Flip

variable {n : ℕ} {α : Type*}

/-- A transversal indexed by its colors. -/
def Rainbow (col : α → Fin n) (t : Fin n → α) : Prop := ∀ i, col (t i) = i

/-- The set of labels in a tuple. -/
def chosen [DecidableEq α] (t : Fin n → α) : Finset α := Finset.univ.image t

/-- The tuple and its omitted label realize exactly the event set `H`. -/
def Hit [DecidableEq α] (H : Finset α) (t : Fin n → α) (a : α) : Prop :=
  a ∉ chosen t ∧ insert a (chosen t) = H

/-- Sum a row over the labels of one color. -/
def colorSum [Fintype α] (col : α → Fin n) (f : α → ℤ) (i : Fin n) : ℤ :=
  ∑ a ∈ Finset.univ.filter (fun a => col a = i), f a

/-- All signed color sums vanish. -/
def Balanced [Fintype α] (col : α → Fin n) (S : (Fin n → α) → α → ℤ)
    (t : Fin n → α) : Prop := ∀ i, colorSum col (S t) i = 0

/-- The finset counted in the parity theorem. -/
noncomputable def balancedRain [Fintype α] (col : α → Fin n) (S : (Fin n → α) → α → ℤ) :
    Finset (Fin n → α) := by
  classical
  exact Finset.univ.filter fun t => Rainbow col t ∧ Balanced col S t

@[simp] theorem mem_balancedRain [Fintype α] {col : α → Fin n} {S : (Fin n → α) → α → ℤ}
    {t : Fin n → α} : t ∈ balancedRain col S ↔ Rainbow col t ∧ Balanced col S t := by
  classical
  simp [balancedRain]

/-- Sign and proportionality data needed at one event. Only the first array needs
normalization; the second array's values are specified by `unchanged` and `flipped`. -/
structure FlipAt [DecidableEq α] (col : α → Fin n) (H : Finset α)
    (S₁ S₂ : (Fin n → α) → α → ℤ) : Prop where
  zero_chosen : ∀ t, Rainbow col t → ∀ a ∈ chosen t, S₁ t a = 0
  unit_omitted : ∀ t, Rainbow col t → ∀ a ∉ chosen t, S₁ t a = 1 ∨ S₁ t a = -1
  unchanged : ∀ t, Rainbow col t → ∀ a, ¬ Hit H t a → S₂ t a = S₁ t a
  flipped : ∀ t, Rainbow col t → ∀ a, Hit H t a → S₂ t a = -S₁ t a
  align : ∀ t u, Rainbow col t → Rainbow col u → ∀ a b, Hit H t a → Hit H u b →
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ ∀ z ∉ H, S₁ t z = ε * S₁ u z

section Partners

variable [DecidableEq α] {col : α → Fin n} {t : Fin n → α} {H : Finset α} {a z : α}

private theorem mem_chosen : z ∈ chosen t ↔ ∃ i, t i = z := by simp [chosen]

private theorem apply_mem_chosen (t : Fin n → α) (i : Fin n) : t i ∈ chosen t :=
  mem_chosen.mpr ⟨i, rfl⟩

private theorem value_of_mem (hr : Rainbow col t) (hz : z ∈ chosen t) : t (col z) = z := by
  obtain ⟨i, rfl⟩ := mem_chosen.mp hz
  rw [hr i]

private theorem in_event (ha : Hit H t a) : a ∈ H := by
  rw [← ha.2]
  exact Finset.mem_insert_self _ _

/-- Swapping to the omitted label gives the only other affected rainbow tuple. -/
private theorem partner (ht : Rainbow col t) (ha : Hit H t a) :
    ∃ (u : Fin n → α) (b : α), u ≠ t ∧ Rainbow col u ∧ Hit H u b ∧ col b = col a ∧
      ∀ v, Rainbow col v → (∃ w, Hit H v w) → v = t ∨ v = u := by
  classical
  let j := col a
  let b := t j
  let u := Function.update t j a
  have hb : col b = j := ht j
  have huj : u j = a := by simp [u]
  have hun (i : Fin n) (hi : i ≠ j) : u i = t i := by simp [u, hi]
  have hu : Rainbow col u := by
    intro i
    by_cases hi : i = j
    · subst i; rw [huj]
    · rw [hun i hi, ht i]
  have hab : a ≠ b := by
    intro he
    apply ha.1
    rw [he]
    exact apply_mem_chosen t j
  have hut : u ≠ t := fun he => hab (huj.symm.trans (congrFun he j))
  have hbu : b ∉ chosen u := by
    intro he
    have e := value_of_mem hu he
    rw [hb, huj] at e
    exact hab e
  have hH : insert b (chosen u) = H := by
    rw [← ha.2]
    ext z
    simp only [Finset.mem_insert, mem_chosen]
    constructor
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inr ⟨j, rfl⟩
      · by_cases hi : i = j
        · subst i; exact Or.inl huj
        · exact Or.inr ⟨i, (hun i hi).symm⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact Or.inr ⟨j, huj⟩
      · by_cases hi : i = j
        · subst i; exact Or.inl rfl
        · exact Or.inr ⟨i, hun i hi⟩
  refine ⟨u, b, hut, hu, ⟨hbu, hH⟩, hb, ?_⟩
  intro v hv ⟨w, hw⟩
  have hvH (i : Fin n) : v i = a ∨ v i ∈ chosen t := by
    have hz : v i ∈ H := by
      rw [← hw.2]
      exact Finset.mem_insert_of_mem (apply_mem_chosen v i)
    rwa [← ha.2, Finset.mem_insert] at hz
  have hat (i : Fin n) (hi : i ≠ j) : v i = t i := by
    rcases hvH i with he | hmem
    · exact (hi ((hv i).symm.trans (congrArg col he))).elim
    · have he := value_of_mem ht hmem
      rw [hv i] at he
      exact he.symm
  by_cases hj : v j = a
  · right; funext i
    by_cases hi : i = j
    · subst i; exact hj.trans huj.symm
    · exact (hat i hi).trans (hun i hi).symm
  · left; funext i
    by_cases hi : i = j
    · subst i
      have he := value_of_mem ht ((hvH j).resolve_left hj)
      rw [hv j] at he
      exact he.symm
    · exact hat i hi

end Partners

section Sums

variable [Fintype α] [DecidableEq α]
variable {col : α → Fin n} {H : Finset α} {t u : Fin n → α} {a b : α}
variable {S₁ S₂ : (Fin n → α) → α → ℤ}

/-- Part of a signed color sum contributed by labels outside `H`. -/
private def outside (col : α → Fin n) (H : Finset α) (f : α → ℤ) (i : Fin n) : ℤ :=
  ∑ z ∈ Finset.univ.filter (fun z => col z = i), if z ∈ H then 0 else f z

private theorem decompose {f g : α → ℤ} (ha : Hit H t a) (hzero : ∀ z ∈ chosen t, f z = 0)
    (hoff : ∀ z ∉ H, f z = g z) (i : Fin n) :
    colorSum col f i = outside col H g i + (if col a = i then f a else 0) := by
  classical
  have hpoint (z : α) : f z = (if z ∈ H then 0 else g z) + (if z = a then f a else 0) := by
    by_cases hza : z = a
    · subst z; simp [in_event ha]
    · by_cases hz : z ∈ H
      · have hzt : z ∈ chosen t := by
          rw [← ha.2, Finset.mem_insert] at hz
          exact hz.resolve_left hza
        simp [hz, hza, hzero z hzt]
      · simp [hz, hza, hoff z hz]
  calc
    colorSum col f i = ∑ z ∈ Finset.univ.filter (fun z => col z = i),
        ((if z ∈ H then 0 else g z) + (if z = a then f a else 0)) :=
      Finset.sum_congr rfl fun z _ => hpoint z
    _ = _ := by simp [Finset.sum_add_distrib, outside]

private theorem forms (h : FlipAt col H S₁ S₂) (ht : Rainbow col t) (ha : Hit H t a)
    (i : Fin n) :
    (colorSum col (S₁ t) i = outside col H (S₁ t) i + (if col a = i then S₁ t a else 0)) ∧
    (colorSum col (S₂ t) i = outside col H (S₁ t) i + (if col a = i then -S₁ t a else 0)) := by
  constructor
  · exact decompose ha (h.zero_chosen t ht) (fun _ _ => rfl) i
  · have hzero (z : α) (hz : z ∈ chosen t) : S₂ t z = 0 := by
      rw [h.unchanged t ht z (fun e => e.1 hz), h.zero_chosen t ht z hz]
    have hoff (z : α) (hz : z ∉ H) : S₂ t z = S₁ t z :=
      h.unchanged t ht z (fun e => hz (in_event e))
    rw [decompose ha hzero hoff i, h.flipped t ht a ha]

private theorem outside_mul {f g : α → ℤ} {ε : ℤ} (hoff : ∀ z ∉ H, f z = ε * g z)
    (i : Fin n) : outside col H f i = ε * outside col H g i := by
  unfold outside
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  by_cases hz : z ∈ H
  · simp [hz]
  · simp [hz, hoff z hz]

omit [DecidableEq α] in
private theorem bal_iff_of_mul {F G : (Fin n → α) → α → ℤ} {ε : ℤ} (he : ε ≠ 0)
    (hs : ∀ i, colorSum col (F t) i = ε * colorSum col (G u) i) :
    Balanced col F t ↔ Balanced col G u := by
  apply forall_congr'
  intro i
  rw [hs i]
  simp [he]

/-- At the two partner tuples the balance tests match either in parallel or crosswise. -/
private theorem balance_pair (h : FlipAt col H S₁ S₂) (ht : Rainbow col t) (hu : Rainbow col u)
    (ha : Hit H t a) (hb : Hit H u b) (hcol : col b = col a) :
    ((Balanced col S₁ t ↔ Balanced col S₁ u) ∧ (Balanced col S₂ t ↔ Balanced col S₂ u)) ∨
    ((Balanced col S₁ t ↔ Balanced col S₂ u) ∧ (Balanced col S₂ t ↔ Balanced col S₁ u)) := by
  obtain ⟨ε, hε, hoff⟩ := h.align t u ht hu a b ha hb
  have he : ε ≠ 0 := by rcases hε with he | he <;> omega
  have hv : S₁ t a = ε * S₁ u b ∨ S₁ t a = -(ε * S₁ u b) := by
    rcases h.unit_omitted t ht a ha.1 with hx | hx <;>
      rcases h.unit_omitted u hu b hb.1 with hy | hy <;>
      rcases hε with he | he <;> simp [hx, hy, he]
  have hm (x y : ℤ) (hxy : x = ε * y) (i : Fin n) :
      outside col H (S₁ t) i + (if col a = i then x else 0) =
      ε * (outside col H (S₁ u) i + (if col b = i then y else 0)) := by
    rw [outside_mul hoff, hcol, mul_add, hxy]
    split <;> simp
  rcases hv with hp | hn
  · left; constructor
    · apply bal_iff_of_mul he
      intro i
      rw [(forms h ht ha i).1, (forms h hu hb i).1]
      exact hm _ _ hp i
    · apply bal_iff_of_mul he
      intro i
      rw [(forms h ht ha i).2, (forms h hu hb i).2]
      exact hm _ _ (by rw [hp]; ring) i
  · right; constructor
    · apply bal_iff_of_mul he
      intro i
      rw [(forms h ht ha i).1, (forms h hu hb i).2]
      exact hm _ _ (by rw [hn]; ring) i
    · apply bal_iff_of_mul he
      intro i
      rw [(forms h ht ha i).2, (forms h hu hb i).1]
      exact hm _ _ (by rw [hn]; ring) i

end Sums

/-- Counting version of the parallel-or-crosswise alternative for two distinguished points. -/
private theorem card_mod_two_pair {β : Type*} [DecidableEq β] (A B : Finset β)
    {t u : β} (hne : t ≠ u) (hrest : ∀ v, v ≠ t → v ≠ u → (v ∈ A ↔ v ∈ B))
    (hp : ((t ∈ A ↔ u ∈ A) ∧ (t ∈ B ↔ u ∈ B)) ∨
          ((t ∈ A ↔ u ∈ B) ∧ (t ∈ B ↔ u ∈ A))) : A.card % 2 = B.card % 2 := by
  classical
  let p : Finset β := {t, u}
  have hr : A \ p = B \ p := by
    ext v
    simp only [Finset.mem_sdiff, p, Finset.mem_insert, Finset.mem_singleton, not_or]
    exact and_congr_left fun h => hrest v h.1 h.2
  have hcount (s : Finset β) :
      (s ∩ p).card = (if t ∈ s then 1 else 0) + (if u ∈ s then 1 else 0) := by
    have hs : s ∩ p = p.filter (· ∈ s) := by ext v; simp [and_comm]
    rw [hs]
    by_cases ht : t ∈ s <;> by_cases hu : u ∈ s <;>
      simp [p, Finset.filter_insert, Finset.filter_singleton, ht, hu, hne]
  have hA := Finset.card_sdiff_add_card_inter A p
  have hB := Finset.card_sdiff_add_card_inter B p
  rw [hr, hcount] at hA
  rw [hcount] at hB
  rcases hp with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · simp only [h₁] at hA
    simp only [h₂] at hB
    omega
  · simp only [h₁, ← h₂] at hA
    omega

/-- Changing precisely the signs of one event preserves the parity of the number
of balanced rainbow transversals. In particular, this also covers a set `H` that is
not realized by any rainbow tuple and omitted label: then the finsets are equal. -/
theorem card_balancedRain_mod_two [Fintype α] [DecidableEq α] {col : α → Fin n}
    {H : Finset α} {S₁ S₂ : (Fin n → α) → α → ℤ} (h : FlipAt col H S₁ S₂) :
    (balancedRain col S₁).card % 2 = (balancedRain col S₂).card % 2 := by
  classical
  have hstable (v : Fin n → α) (hno : Rainbow col v → ∀ a, ¬ Hit H v a) :
      v ∈ balancedRain col S₁ ↔ v ∈ balancedRain col S₂ := by
    simp only [mem_balancedRain]
    apply and_congr_right
    intro hv
    have hs : S₂ v = S₁ v := funext fun a => h.unchanged v hv a (hno hv a)
    simp only [Balanced, hs]
  by_cases hex : ∃ (t : Fin n → α) (a : α), Rainbow col t ∧ Hit H t a
  · obtain ⟨t, a, ht, ha⟩ := hex
    obtain ⟨u, b, hut, hu, hb, hcol, hclass⟩ := partner ht ha
    apply card_mod_two_pair _ _ hut.symm
    · intro v hvt hvu
      apply hstable
      intro hv w hw
      exact (hclass v hv ⟨w, hw⟩).elim hvt hvu
    · simpa only [mem_balancedRain, ht, hu, true_and] using balance_pair h ht hu ha hb hcol
  · have heq : balancedRain col S₁ = balancedRain col S₂ := by
      ext v
      exact hstable v fun hv a ha => hex ⟨v, a, hv, ha⟩
    rw [heq]

end Erdos104.Ham.Flip
