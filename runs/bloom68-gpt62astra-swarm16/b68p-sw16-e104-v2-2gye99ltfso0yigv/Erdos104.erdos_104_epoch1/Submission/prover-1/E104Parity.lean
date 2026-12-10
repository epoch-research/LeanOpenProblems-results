import Submission.E104Chain

/-! E104Parity. -/

noncomputable section
attribute [local instance low] Classical.propDecidable

namespace E104Chain
variable {V : Type*}

def pairSum (τ : V → V) : Ch V →ₗ[ZMod 2] Ch V := LinearMap.id + push τ

theorem pairSum_apply (τ : V → V) (c : Ch V) : pairSum τ c = c + push τ c := rfl

theorem pairSum_eq_zero_iff (τ : V → V) (c : Ch V) :
    pairSum τ c = 0 ↔ push τ c = c := by
  change c + push τ c = 0 ↔ _
  exact ⟨fun h ↦ add_left_cancel (h.trans (add_self c).symm), fun h ↦ by rw [h, add_self]⟩

theorem pairSum_d (τ : V → V) (c : Ch V) : pairSum τ (d c) = d (pairSum τ c) := by
  simp only [pairSum_apply, map_add, push_d]

theorem push_involution_apply [DecidableEq V] {τ : V → V} (hτ : Function.Involutive τ)
    (c : Ch V) (s : Finset V) : push τ c s = c (s.image τ) := by
  simpa only [Finset.image_image, hτ.comp_self, Finset.image_id] using
    push_apply_image hτ.injective c (s.image τ)

theorem pairSum_empty {τ : V → V} (hτ : Function.Involutive τ) (c : Ch V) :
    pairSum τ c ∅ = 0 := by
  simp only [pairSum_apply, Finsupp.add_apply, push_involution_apply hτ,
    Finset.image_empty, CharTwo.add_self_eq_zero]

def Avoids (τ : V → V) (c : Ch V) : Prop :=
  ∀ s ∈ c.support, ∀ v ∈ s, τ v ∉ s

theorem Avoids.mono {τ : V → V} {a b : Ch V} (h : Avoids τ b) (hab : a.support ⊆ b.support) :
    Avoids τ a := fun s hs ↦ h s (hab hs)

@[simp] theorem avoids_zero (τ : V → V) : Avoids τ 0 := by simp [Avoids]

theorem Avoids.add {τ : V → V} {a b : Ch V} (ha : Avoids τ a) (hb : Avoids τ b) :
    Avoids τ (a + b) := by
  intro s hs
  rcases Finset.mem_union.mp (Finsupp.support_add hs) with h | h
  · exact ha s h
  · exact hb s h

theorem Avoids.d {τ : V → V} {a : Ch V} (ha : Avoids τ a) : Avoids τ (E104Chain.d a) := by
  intro t ht x hx hτx
  obtain ⟨s, hs, v, _, rfl⟩ := mem_support_d ht
  exact ha s hs x (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hτx)

theorem Avoids.free [DecidableEq V] {τ : V → V} {c : Ch V} (hc : Avoids τ c)
    (s : Finset V) (hs : s ∈ c.support) (hne : s ≠ ∅) : s.image τ ≠ s := by
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  intro heq
  exact hc s hs v hv (heq ▸ Finset.mem_image_of_mem τ hv)

theorem exists_orbit_half [DecidableEq V] {τ : V → V} (hτ : Function.Involutive τ) {c : Ch V}
    (hinv : push τ c = c) (hfree : ∀ s ∈ c.support, s ≠ ∅ → s.image τ ≠ s) :
    ∃ q : Ch V, q.support ⊆ c.support ∧ c = pairSum τ q + c ∅ • gen ∅ := by
  let F : Finset V → Finset V := Finset.image τ
  have hF : Function.Involutive F := fun s ↦ by
    simp only [F, Finset.image_image, hτ.comp_self, Finset.image_id]
  have hcoeff (s : Finset V) : c (F s) = c s := by
    rw [← push_involution_apply hτ, hinv]
  let P (s : Finset V) : Prop := WellOrderingRel s (F s)
  let q : Ch V := c.filter P
  refine ⟨q, ?_, ?_⟩
  · exact (Finsupp.support_filter _ _).le.trans (Finset.filter_subset _ _)
  · ext s
    simp only [pairSum_apply, Finsupp.add_apply, Finsupp.smul_apply,
      push_involution_apply hτ, q, Finsupp.filter_apply]
    change c s = (if WellOrderingRel s (F s) then c s else 0) +
      (if WellOrderingRel (F s) (F (F s)) then c (F s) else 0) + c ∅ • (gen (∅ : Finset V)) s
    rw [hF, hcoeff]
    by_cases hs : s = ∅
    · subst s
      simp [F, gen, irrefl (r := WellOrderingRel)]
    · rw [show (gen (∅ : Finset V)) s = 0 from Finsupp.single_eq_of_ne hs, smul_zero, add_zero]
      rcases trichotomous (r := WellOrderingRel) s (F s) with h | h | h
      · simp [h, asymm h]
      · have hz : c s = 0 := by
          apply Finsupp.notMem_support_iff.mp
          exact fun hmem ↦ hfree s hmem hs h.symm
        simp [hz]
      · simp [h, asymm h]

theorem exists_half_boundary {τ : V → V} (hτ : Function.Involutive τ) {c : Ch V}
    (hc : Avoids τ c) (hinv : pairSum τ c = 0) :
    ∃ q : Ch V, Avoids τ q ∧ d c = pairSum τ (d q) := by
  obtain ⟨q, hsub, hq⟩ := exists_orbit_half hτ ((pairSum_eq_zero_iff _ _).1 hinv) hc.free
  refine ⟨q, hc.mono hsub, ?_⟩
  simpa only [map_add, map_smul, d_gen_empty, smul_zero, add_zero, ← pairSum_d] using congrArg d hq

theorem tower_parity {τ : V → V} (hτ : Function.Involutive τ) {m : ℕ} (b : ℕ → Ch V)
    (hadm : ∀ i ≤ m, Avoids τ (b i)) (hbase : d (b 0) ∅ = 1)
    (hstep : ∀ i < m, d (b (i+1)) = b i + push τ (b i)) :
    b m + push τ (b m) ≠ 0 := by
  have aux : ∀ j ≤ m, ∀ z : Ch V, Avoids τ z → pairSum τ (b j + d z) ≠ 0 := by
    intro j
    induction j with
    | zero =>
      intro hj z hz heven
      obtain ⟨q, _, hq⟩ := exists_half_boundary hτ ((hadm 0 hj).add hz.d) heven
      simp only [map_add, d_d, add_zero] at hq
      exact one_ne_zero (α := ZMod 2) (by rw [← hbase, hq, pairSum_empty hτ])
    | succ j ih =>
      intro hj z hz heven
      obtain ⟨q, hgood, hq⟩ := exists_half_boundary hτ ((hadm _ hj).add hz.d) heven
      simp only [map_add, d_d, add_zero, hstep j (by omega)] at hq
      apply ih (by omega) q hgood
      rw [map_add, pairSum_apply τ (b j), hq, add_self]
  simpa only [map_zero, add_zero, pairSum_apply] using aux m le_rfl 0 (avoids_zero τ)

theorem tower_top_ne_zero {τ : V → V} (hτ : Function.Involutive τ) {m : ℕ} (b : ℕ → Ch V)
    (hadm : ∀ i ≤ m, Avoids τ (b i)) (hbase : d (b 0) ∅ = 1)
    (hstep : ∀ i < m, d (b (i+1)) = b i + push τ (b i)) : b m ≠ 0 := by
  intro hz
  apply tower_parity hτ b hadm hbase hstep
  rw [hz, map_zero, zero_add]

theorem target_tower_conflict {τ : V → V} (hτ : Function.Involutive τ) {m : ℕ}
    (color : V → Fin m) (hfib : ∀ x y, color x = color y → y = x ∨ y = τ x)
    (b : ℕ → Ch V) (hbase : d (b 0) ∅ = 1)
    (hstep : ∀ i < m, d (b (i+1)) = b i + push τ (b i))
    (htop : ∀ s ∈ (b m).support, m < s.card) :
    ∃ i ≤ m, ∃ s ∈ (b i).support, ∃ x ∈ s, τ x ∈ s := by
  by_contra hn
  have hadm : ∀ i ≤ m, Avoids τ (b i) := fun i hi s hs x hx hτx ↦ hn ⟨i, hi, s, hs, x, hx, hτx⟩
  obtain ⟨s, hs⟩ := Finsupp.support_nonempty_iff.mpr (tower_top_ne_zero hτ b hadm hbase hstep)
  have hi : Set.InjOn color (s : Set V) := by
    intro x hx y hy hxy
    rcases hfib x y hxy with hyx | hyτ
    · exact hyx.symm
    · exact (hadm m le_rfl s hs x hx (hyτ ▸ hy)).elim
  have hbound := (s.image color).card_le_univ
  rw [Finset.card_image_of_injOn hi, Fintype.card_fin] at hbound
  exact (Nat.not_lt_of_ge hbound) (htop s hs)

theorem tucker_of_tower {X : Type*} (σ : X → X) {τ : V → V} (hτ : Function.Involutive τ)
    {m : ℕ} (color : V → Fin m) (hfib : ∀ x y, color x = color y → y = x ∨ y = τ x)
    (a : ℕ → Ch X) (hbase : d (a 0) ∅ = 1)
    (hstep : ∀ i < m, d (a (i+1)) = a i + push σ (a i))
    (htop : ∀ s ∈ (a m).support, m < s.card)
    (f : X → V) (hodd : ∀ i < m, ∀ s ∈ (a i).support, ∀ x ∈ s, f (σ x) = τ (f x)) :
    ∃ i ≤ m, ∃ s ∈ (a i).support, ∃ x ∈ s, ∃ y ∈ s, f y = τ (f x) := by
  let b (i : ℕ) := push f (a i)
  have hb : d (b 0) ∅ = 1 := by simpa only [b, ← push_d, push_empty_coeff] using hbase
  have hs : ∀ i < m, d (b (i+1)) = b i + push τ (b i) := by
    intro i hi
    simp only [b, ← push_d, hstep i hi, map_add, push_comp]
    exact congrArg (fun z ↦ push f (a i) + z) (push_congr_on fun s hs x hx ↦ hodd i hi s hs x hx)
  have ht : ∀ t ∈ (b m).support, m < t.card := by
    intro t ht
    obtain ⟨s, hs, hf, rfl⟩ := mem_support_push ht
    rw [Finset.card_image_of_injOn hf]
    exact htop s hs
  obtain ⟨i, hi, t, ht, v, hv, hv'⟩ := target_tower_conflict hτ color hfib b hb hs ht
  obtain ⟨s, hmem, _, rfl⟩ := mem_support_push ht
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨y, hy, hy'⟩ := Finset.mem_image.mp hv'
  exact ⟨i, hi, s, hmem, x, hx, y, hy, hy'⟩

def signFlip {K : Type*} (v : K × Bool) : K × Bool := (v.1, !v.2)

theorem signFlip_involutive {K : Type*} : Function.Involutive (signFlip (K := K)) := by
  rintro ⟨k, s⟩; simp [signFlip]

theorem signFlip_fiber {K : Type*} (x y : K × Bool) (h : x.1 = y.1) :
    y = x ∨ y = signFlip x := by
  obtain ⟨k, b⟩ := x
  obtain ⟨i, c⟩ := y
  change k = i at h
  subst i
  cases b <;> cases c <;> simp [signFlip]

theorem signed_tucker {X : Type*} (σ : X → X) {m : ℕ} (a : ℕ → Ch X) (hbase : d (a 0) ∅ = 1)
    (hstep : ∀ i < m, d (a (i+1)) = a i + push σ (a i)) (htop : ∀ s ∈ (a m).support, m < s.card)
    (f : X → Fin m × Bool)
    (hodd : ∀ i < m, ∀ s ∈ (a i).support, ∀ x ∈ s, f (σ x) = signFlip (f x)) :
    ∃ i ≤ m, ∃ s ∈ (a i).support, ∃ x ∈ s, ∃ y ∈ s, f y = signFlip (f x) :=
  tucker_of_tower σ signFlip_involutive Prod.fst signFlip_fiber a hbase hstep htop f hodd

end E104Chain
