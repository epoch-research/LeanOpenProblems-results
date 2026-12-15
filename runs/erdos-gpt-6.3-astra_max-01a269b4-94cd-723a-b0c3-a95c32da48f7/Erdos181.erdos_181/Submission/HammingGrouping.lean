import Submission.Spheres

/-!
# Grouping the neighbours of every cube vertex

Choose centers successively; label each vertex by the first center at distance
exactly `r` from it, if there is one, and by itself otherwise. For each star,
track the first `k` centers on its outer boundary and which of the `n` directions
are not hit by them. Use a potential counting uncovered `k`-sets to choose a
sequence of centers that works simultaneously at all stars.
-/

noncomputable section
namespace Erdos181.Hamming
open Finset
variable {n r k : ℕ} {q : ℝ}

/-- `budget` counts further outer centers; `dirs` the directions still uncovered. -/
structure State (n : ℕ) where
  budget : ℕ
  dirs : Finset (Fin n)

namespace State

def cost (k : ℕ) (q : ℝ) (s : State n) : ℝ := (#s.dirs).choose k * q ^ s.budget

def advance (r : ℕ) (v c : Vertex n) (s : State n) : State n :=
  if 0 < s.budget ∧ #(diff v c) = r+1 then
    ⟨s.budget-1, s.dirs \ diff v c⟩
  else s

lemma cost_nonneg (s : State n) (k : ℕ) (hq : 0 < q) : 0 ≤ s.cost k q := by
  unfold cost
  positivity

lemma active (s : State n) (hc : s.cost k q < 1) (hd : k ≤ #s.dirs) : 0 < s.budget := by
  by_contra! h
  simp only [cost, Nat.eq_zero_of_le_zero h, pow_zero, mul_one] at hc
  have hh : 1 ≤ (#s.dirs).choose k := Nat.choose_pos hd
  exact not_lt.mpr (by exact_mod_cast hh) hc

lemma outer_total (s : State n) (v : Vertex n) (r k : ℕ) (q : ℝ) (ha : 0 < s.budget) :
    ∑ c ∈ sphere v (r+1), (s.advance r v c).cost k q =
      ((#s.dirs).choose k : ℝ) * (n-k).choose (r+1) * q^(s.budget - 1) := by
  rw [← Nat.cast_mul, ← uncovered v, Nat.cast_sum, sum_mul]
  apply sum_congr rfl
  intro c hc
  rw [advance, if_pos ⟨ha,mem_sphere.mp hc⟩]
  rfl

lemma improves (s : State n) (v : Vertex n) (hq : 0 < q)
    (hmiss : ((n-k).choose (r+1) : ℝ) < q * n.choose (r+1))
    (hc : s.cost k q < 1) (hd : k ≤ #s.dirs) :
    ∑ c, (s.advance r v c).cost k q < ∑ _ : Vertex n, s.cost k q := by
  have ha := s.active hc hd
  let p := fun c ↦ #(diff v c) = r+1
  rw [← sum_filter_add_sum_filter_not univ p (fun c ↦ (s.advance r v c).cost k q),
      ← sum_filter_add_sum_filter_not univ p (fun _ ↦ s.cost k q)]
  apply add_lt_add_of_lt_of_le
  · change (∑ c ∈ sphere v (r+1), (s.advance r v c).cost k q) <
        ∑ _ ∈ sphere v (r+1), s.cost k q
    rw [outer_total _ _ _ _ _ ha, sum_const, nsmul_eq_mul, card_sphere, cost]
    have hx : (0:ℝ) < (#s.dirs).choose k := by exact_mod_cast Nat.choose_pos hd
    calc
      _ < ((#s.dirs).choose k : ℝ) * (q * n.choose (r+1)) * q^(s.budget - 1) :=
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hmiss hx) (by positivity)
      _ = _ := by
        rw [show q^s.budget = q^(s.budget-1) * q by rw [← pow_succ, Nat.sub_add_cancel ha]]
        ring
  · apply sum_le_sum
    intro c h
    have hn : #(diff v c) ≠ r+1 := (mem_filter.mp h).2
    rw [advance, if_neg (fun e ↦ hn e.2)]

lemma nonincrease (s : State n) (v : Vertex n) (hq : 0 < q)
    (hmiss : ((n-k).choose (r+1) : ℝ) < q * n.choose (r+1))
    (hc : s.cost k q < 1) :
    ∑ c, (s.advance r v c).cost k q ≤ ∑ _ : Vertex n, s.cost k q := by
  by_cases h : k ≤ #s.dirs
  · exact (s.improves v hq hmiss hc h).le
  apply sum_le_sum
  intro c _
  have hd : #(s.advance r v c).dirs < k := by
    unfold advance
    split
    · exact lt_of_le_of_lt (card_le_card sdiff_subset) (not_le.mp h)
    · exact not_le.mp h
  simp only [cost, Nat.choose_eq_zero_of_lt hd, Nat.choose_eq_zero_of_lt (not_le.mp h),
    Nat.cast_zero, zero_mul, le_refl]

/-- Prepend a center to a labeling. -/
def prepend (r : ℕ) (c : Vertex n) (f : Vertex n → Vertex n) (w : Vertex n) :=
  if #(diff w c) = r then c else f w

lemma width (s : State n) (v c : Vertex n) (f : Vertex n → Vertex n)
    (hr : r < k) (hc : s.cost k q < 1)
    (hw : #((s.advance r v c).dirs.image (f ∘ star v)) ≤ (s.advance r v c).budget + k) :
    #(s.dirs.image (prepend r c f ∘ star v)) ≤ s.budget + k := by
  by_cases hd : k ≤ #s.dirs
  case neg => exact card_image_le.trans (by omega)
  have ha := s.active hc hd
  by_cases h : #(diff v c) = r+1
  · rw [advance, if_pos ⟨ha,h⟩] at hw
    have sub : s.dirs.image (prepend r c f ∘ star v) ⊆
        insert c ((s.dirs \ diff v c).image (f ∘ star v)) := by
      rintro w hw'
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hw'
      simp only [Function.comp_apply, prepend]
      split
      · exact mem_insert_self _ _
      · next hn =>
        have hi' : i ∉ diff v c := fun hi' ↦ hn (star_covered.mpr (.inl ⟨h,hi'⟩))
        exact mem_insert_of_mem (mem_image.mpr ⟨i, mem_sdiff.mpr ⟨hi,hi'⟩,rfl⟩)
    apply (card_le_card sub).trans
    exact (card_insert_le _ _).trans ((Nat.add_le_add_right hw 1).trans (by dsimp; omega))
  by_cases h' : #(diff v c) + 1 = r
  · have sub : s.dirs.image (prepend r c f ∘ star v) ⊆
        insert c ((diff v c).image (f ∘ star v)) := by
      rintro w hw'
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw'
      simp only [Function.comp_apply, prepend]
      split
      · exact mem_insert_self _ _
      · next hn =>
        have hi : i ∈ diff v c := by
          by_contra hi
          exact hn (star_covered.mpr (.inr ⟨h',hi⟩))
        exact mem_insert_of_mem (mem_image.mpr ⟨i, hi, rfl⟩)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      ((Nat.add_le_add_right card_image_le 1).trans (by omega)))
  · rw [advance, if_neg (fun e ↦ h e.2)] at hw
    have he : prepend r c f ∘ star v = f ∘ star v := by
      funext i
      simp [prepend, star_covered, h, h']
    rwa [he]

end State

def potential (k : ℕ) (q : ℝ) (s : Vertex n → State n) : ℝ := ∑ v, (s v).cost k q

lemma choose_center (s : Vertex n → State n) (hq : 0 < q)
    (hmiss : ((n-k).choose (r+1) : ℝ) < q * n.choose (r+1))
    (hc : ∀ v, (s v).cost k q < 1) (hd : ∃ v, k ≤ #(s v).dirs) :
    ∃ c, potential k q (fun v ↦ (s v).advance r v c) < potential k q s ∧
      ∑ v, ((s v).advance r v c).budget < ∑ v, (s v).budget := by
  have ht : ∑ c, potential k q (fun v ↦ (s v).advance r v c) <
      ∑ _ : Vertex n, potential k q s := by
    unfold potential
    rw [sum_comm, sum_comm (s := univ) (t := univ) (f := fun _ : Vertex n ↦ fun v ↦ (s v).cost k q)]
    obtain ⟨v,hv⟩ := hd
    exact sum_lt_sum (fun u _ ↦ (s u).nonincrease _ hq hmiss (hc u))
      ⟨v,mem_univ _,(s v).improves _ hq hmiss (hc v) hv⟩
  obtain ⟨c, -, hp⟩ := exists_lt_of_sum_lt ht
  refine ⟨c,hp,sum_lt_sum (fun v _ ↦ ?_) ?_⟩
  · unfold State.advance
    split <;> simp
  · obtain ⟨v,hv,h⟩ := exists_lt_of_sum_lt hp
    refine ⟨v,hv,?_⟩
    simp only [State.advance] at h ⊢
    split at h
    · next hh =>
      rw [if_pos hh]
      dsimp only
      exact Nat.sub_lt hh.1 (by decide)
    · exact (lt_irrefl _ h).elim

lemma build (hr : r < k) (hq : 0 < q)
    (hmiss : ((n-k).choose (r+1) : ℝ) < q * n.choose (r+1))
    (s : Vertex n → State n) (hp : potential k q s < 1) :
    ∃ f : Vertex n → Vertex n, (∀ w, f w = w ∨ #(diff w (f w)) = r) ∧
      ∀ v, #((s v).dirs.image (f ∘ star v)) ≤ (s v).budget + k := by
  by_cases hd : ∃ v, k ≤ #(s v).dirs
  case neg =>
    push Not at hd
    exact ⟨id, fun _ ↦ .inl rfl, fun v ↦ card_image_le.trans <| (hd v).le.trans (Nat.le_add_left ..)⟩
  have hc (v) : (s v).cost k q < 1 :=
    lt_of_le_of_lt (single_le_sum (f := fun u ↦ (s u).cost k q)
      (fun u _ ↦ (s u).cost_nonneg k hq) (mem_univ v)) hp
  obtain ⟨c,hc',hm⟩ := choose_center s hq hmiss hc hd
  obtain ⟨f,hf,hw⟩ := build hr hq hmiss _ (hc'.trans hp)
  refine ⟨State.prepend r c f, ?_, fun v ↦ (s v).width v c f hr (hc v) (hw v)⟩
  intro w
  unfold State.prepend
  split
  · exact .inr ‹_›
  · exact hf w
termination_by ∑ v, (s v).budget

/-- Existence of small groups leaving few distinct labels on every star. -/
theorem labels (hr : r < k) (hq : 0 < q)
    (hmiss : ((n-k).choose (r+1) : ℝ) < q * n.choose (r+1)) (hsmall : (4:ℝ)^n * q^k < 1) :
    Nonempty (Labels n (2*k) (n^r+1)) := by
  let s : Vertex n → State n := fun _ ↦ ⟨k,univ⟩
  have hp : potential k q s < 1 := by
    simp only [potential, s, State.cost, card_univ, Fintype.card_fin, sum_const,
      nsmul_eq_mul, card_vertex, Nat.cast_pow, Nat.cast_ofNat]
    calc
      _ ≤ (2:ℝ)^n * (2^n * q^k) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (by exact_mod_cast Nat.choose_le_two_pow n k) (by positivity)) (by positivity)
      _ = (4:ℝ)^n * q^k := by rw [← mul_assoc, ← mul_pow]; norm_num
      _ < _ := hsmall
  obtain ⟨f,hf,hw⟩ := build hr hq hmiss s hp
  refine ⟨f, ?_, fun v ↦ ?_⟩
  · intro v
    have sub : (univ.filter fun u ↦ f u = v) ⊆ insert v (sphere v r) := by
      intro u hu
      obtain rfl := (mem_filter.mp hu).2
      rcases hf u with h | h
      · exact mem_insert.mpr (.inl h.symm)
      · exact mem_insert_of_mem (mem_sphere.mpr ((congrArg card (diff_comm _ _)).trans h))
    exact (card_le_card sub).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_sphere v r).le.trans (Nat.choose_le_pow ..)) _))
  · rw [two_mul]
    exact hw v

end Erdos181.Hamming
