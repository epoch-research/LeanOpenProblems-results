import Submission.Near.Base

namespace Near508
noncomputable section

namespace Angular

open Complex

/-- Descents for the cyclic words, and crossings of the distinguished edge. -/
def q (x y : Fin 3) : K := if y < x then 1 else 0

def crossing (x y : Fin 3) : K :=
  if (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0) then 1 else 0

theorem square : ∀ i j m n : Fin 3, i ≠ j → i ≠ n → m ≠ j → m ≠ n →
    q i j + q m n = crossing i m + crossing j n := by decide

set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 800000 in
/-- A proper hexagon of even descent parity has distinct neighbors at vertex zero.
Thus this vertex is forced by those neighbors. -/
theorem forced : ∀ i j k l m n : Fin 3,
    i ≠ j → j ≠ k → k ≠ l → l ≠ m → m ≠ n → n ≠ i →
    q i j + q j k + q k l + (q l m + q m n + q n i) ≠ 1 →
    ∀ t : Fin 3, t ≠ j → n ≠ t → i = t := by decide

/-- The rotation by π/3 about the origin. -/
def ω : ℂ := (1 + I * (Real.sqrt 3 : ℂ)) / 2

theorem omega_sq : ω ^ 2 = ω - 1 := by
  have h : (I * (Real.sqrt 3 : ℂ)) ^ 2 = -3 := by
    rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold ω
  linear_combination h / 4

theorem omega_cube : ω ^ 3 = -1 := by
  rw [pow_succ, omega_sq, sub_mul, ← sq, omega_sq]; ring

theorem omega_norm : ‖ω‖ = 1 := by
  have h : ‖ω‖ ^ 3 = 1 := by rw [← norm_pow, omega_cube, norm_neg, norm_one]
  exact (pow_left_inj₀ (norm_nonneg ω) zero_le_one (by decide : (3 : ℕ) ≠ 0)).mp
    (by rw [h, one_pow])

def rot (x : ℂ) : ℂ := ω * x

@[simp] theorem rot_cube (x : ℂ) : rot (rot (rot x)) = -x := by
  unfold rot
  rw [show ω * (ω * (ω * x)) = ω ^ 3 * x by ring, omega_cube, neg_one_mul]

@[simp] theorem rot_norm (x : ℂ) : ‖rot x‖ = ‖x‖ := by
  rw [rot, norm_mul, omega_norm, one_mul]

@[simp] theorem rot_dist (x y : ℂ) : dist (rot x) (rot y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, rot, rot, ← mul_sub, norm_mul, omega_norm, one_mul]

theorem rot_chord (x : ℂ) : dist (rot x) x = ‖x‖ := by
  rw [dist_eq_norm, rot, ← sub_one_mul, ← omega_sq, norm_mul, norm_pow, omega_norm, one_pow,
    one_mul]

/-- Recode the three available colors. -/
def label (a b x : C) : Fin 3 := if x = a then 0 else if x = b then 2 else 1

lemma label_zero (a b x : C) : label a b x = 0 ↔ x = a := by
  unfold label; split_ifs <;> simp_all

lemma label_two {a b : C} (hab : a ≠ b) (x : C) : label a b x = 2 ↔ x = b := by
  unfold label; split_ifs <;> simp_all

lemma label_crossing {a b : C} (hab : a ≠ b) (x y : C) :
    crossing (label a b x) (label a b y) = edge a b x y := by
  simp only [crossing, label_zero, label_two hab, edge]

lemma label_ne {S : V} (hs : S.card = 3) {a b i j : C} (hab : a ≠ b)
    (ha : a ∉ S) (hb : b ∉ S) (hi : i ∉ S) (hj : j ∉ S) (h : i ≠ j) :
    label a b i ≠ label a b j := by
  intro he
  have h0 : i = a ↔ j = a := by rw [← label_zero a b i, ← label_zero a b j, he]
  have h2 : i = b ↔ j = b := by rw [← label_two hab i, ← label_two hab j, he]
  let T := (Sᶜ.erase a).erase b
  have ht : T.card = 1 := by
    have hb' : b ∈ Sᶜ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_compl.mpr hb⟩
    unfold T
    rw [Finset.card_erase_of_mem hb',
      Finset.card_erase_of_mem (Finset.mem_compl.mpr ha), Finset.card_compl, hs]
    decide
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp ht
  have mi : i ∈ T := by simp only [T, Finset.mem_erase, Finset.mem_compl]; grind
  have mj : j ∈ T := by simp only [T, Finset.mem_erase, Finset.mem_compl]; grind
  rw [hd, Finset.mem_singleton] at mi mj
  exact h (mi.trans mj.symm)

variable {r : ℝ} {x y : ℂ}

def Far (r : ℝ) (x : ℂ) : Prop := |‖x‖ - r| < 4

lemma Far.turn (h : Far r x) : Far r (rot x) := by simpa [Far] using h
lemma Far.neg (h : Far r x) : Far r (-x) := by simpa [Far] using h

lemma Far.bound (hx : Far r x) (hr : 100 < r) {o : ℂ} (ho : ‖o‖ ≤ 10*r) :
    ‖o + x‖ ≤ 20*r := by
  linarith [(abs_lt.mp hx).2, norm_add_le o x]

lemma perturb {d e : ℝ} (h : |d - e| ≤ 2) (he : |e - r| < 4) : |d - r| < 20 := by
  rw [abs_le] at h
  rw [abs_lt] at he ⊢
  constructor <;> linarith

lemma outside (hr : 100 < r) {f : ℂ → C} (hf : Avoids f r) {o : ℂ} (ho : ‖o‖ ≤ 10*r)
    {S : V}
    (hp : ∀ c ∈ S, ∃ z, f z = c ∧ dist z o ≤ 2) (hx : Far r x) : f (o + x) ∉ S := by
  intro h
  obtain ⟨z, hz, hz'⟩ := hp _ h
  have bz : ‖z‖ ≤ 20*r := by
    have hzo := dist_triangle z o 0
    rw [dist_zero_right, dist_zero_right] at hzo
    linarith
  apply hf z (o + x) bz (hx.bound hr ho) _ hz
  have hd := (abs_dist_sub_le z o (o + x)).trans hz'
  rw [dist_comm o, dist_eq_norm (o + x) o, add_sub_cancel_left] at hd
  exact perturb hd hx

/-- The relation on the whole annulus needed for angular comparisons. -/
def Compatible (r : ℝ) (k : ℂ → Fin 3) : Prop :=
  ∀ {x y}, Far r x → Far r y → dist x y ≤ 1 → k x ≠ k (rot y)

lemma compatible (hr : 100 < r) {f : ℂ → C} (hf : Avoids f r) {o : ℂ} (ho : ‖o‖ ≤ 10*r)
    {S : V} (hs : S.card = 3)
    (hp : ∀ c ∈ S, ∃ z, f z = c ∧ dist z o ≤ 2) {a b : C} (hab : a ≠ b)
    (ha : a ∉ S) (hb : b ∉ S) : Compatible r (fun x => label a b (f (o + x))) := by
  intro x y hx hy hxy
  apply label_ne hs hab ha hb (outside hr hf ho hp hx) (outside hr hf ho hp hy.turn)
  apply hf _ _ (hx.bound hr ho) (hy.turn.bound hr ho)
  rw [dist_add_left]
  have hd := (abs_dist_sub_le x y (rot y)).trans hxy
  rw [dist_comm y, rot_chord] at hd
  exact perturb (hd.trans (by norm_num)) hy

variable {k : ℂ → Fin 3}

lemma Compatible.next (hk : Compatible r k) (hx : Far r x) : k x ≠ k (rot x) :=
  hk hx hx (by simp)

lemma Compatible.last (hk : Compatible r k) (hx : Far r x) (hy : Far r y)
    (h : dist x y ≤ 1) : k (rot (rot x)) ≠ k (-y) := by
  simpa only [rot_cube] using hk hx.turn.turn hy.turn.turn (by simpa using h)

/-- Parity of descents on a directed half-hexagon, and on the full hexagon. -/
def half (k : ℂ → Fin 3) (x : ℂ) : K :=
  q (k x) (k (rot x)) + q (k (rot x)) (k (rot (rot x))) + q (k (rot (rot x))) (k (-x))

def total (k : ℂ → Fin 3) (x : ℂ) : K := half k x + half k (-x)

lemma Compatible.square (hk : Compatible r k) (hx : Far r x) (hy : Far r y)
    (h : dist x y ≤ 1) : q (k x) (k (rot x)) + q (k y) (k (rot y)) =
      crossing (k x) (k y) + crossing (k (rot x)) (k (rot y)) :=
  Angular.square _ _ _ _ (hk.next hx) (hk hx hy h) (hk hy hx (dist_comm x y ▸ h)) (hk.next hy)

lemma Compatible.half_add (hk : Compatible r k) (hx : Far r x) (hy : Far r y)
    (h : dist x y ≤ 1) : half k x + half k y =
      crossing (k x) (k y) + crossing (k (-x)) (k (-y)) := by
  have h₀ := hk.square hx hy h
  have h₁ := hk.square hx.turn hy.turn (by simpa using h)
  have h₂ := hk.square hx.turn.turn hy.turn.turn (by simpa using h)
  simp only [rot_cube] at h₂
  unfold half
  rw [show ∀ a b c d e f : K, a + b + c + (d + e + f) = (a + d) + (b + e) + (c + f)
        from fun _ _ _ _ _ _ => by abel, h₀, h₁, h₂]
  have cancel : ∀ a b c : K, a + b + (b + c) = a + c := by decide
  rw [cancel, cancel]

lemma Compatible.total_eq (hk : Compatible r k) (hx : Far r x) (hy : Far r y)
    (h : dist x y ≤ 1) : total k x = total k y := by
  apply add_pair
  unfold total
  rw [add_add_add_comm, hk.half_add hx hy h, hk.half_add hx.neg hy.neg (by simpa using h),
    neg_neg, neg_neg, add_comm (crossing (k (-x)) (k (-y))), twice]

/-- When descent parity is even, the color at the initial vertex cannot change locally. -/
lemma Compatible.rigid (hk : Compatible r k) (hx : Far r x) (hy : Far r y)
    (h : dist x y ≤ 1) (ht : total k x ≠ 1) : k x = k y := by
  simp only [total, half, neg_neg] at ht
  apply forced _ _ _ _ _ _ (hk.next hx) (hk.next hx.turn) (hk.last hx hx (by simp))
    (hk.next hx.neg) (hk.next hx.neg.turn) _ ht _ (hk hy hx (dist_comm x y ▸ h))
  · simpa only [neg_neg] using hk.last hx.neg hy.neg (by simpa using h)
  · simpa only [neg_neg] using hk.last hx.neg hx.neg (by simp)

/-- Record the initial color only for frozen words. This record is locally constant,
even though the original coloring need not have any regularity. -/
def record (k : ℂ → Fin 3) (x : ℂ) : Option (Fin 3) :=
  if total k x = 1 then none else some (k x)

lemma Compatible.record_eq (hk : Compatible r k) (hx : Far r x) (hy : Far r y)
    (h : dist x y ≤ 1) : record k x = record k y := by
  unfold record
  rw [← hk.total_eq hx hy h]
  split
  · rfl
  · exact congrArg some (hk.rigid hx hy h ‹_›)

lemma Compatible.odd (hk : Compatible r k) (hx : Far r x) : total k x = 1 := by
  have hs := isPreconnected_sphere (by simp) (0 : ℂ) ‖x‖
  have hfar : ∀ y ∈ Metric.sphere (0 : ℂ) ‖x‖, Far r y := by
    intro y hy
    simp only [Metric.mem_sphere, dist_zero_right] at hy
    rwa [Far, hy]
  have hrec : record k x = record k (rot x) := by
    refine hs.induction₂ (fun y z => record k y = record k z) ?_
      (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) (by simp) (by simp)
    intro y hy
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds y zero_lt_one)] with z hz hz'
    exact hk.record_eq (hfar y hy) (hfar z hz) (by rw [dist_comm]; exact le_of_lt hz')
  by_contra h
  rw [record, if_neg h, record] at hrec
  split at hrec
  · contradiction
  · exact hk.next hx (Option.some.inj hrec)

end Angular

open Angular

theorem angular {r : ℝ} (hr : 100 < r) {f : ℂ → C} (hf : Avoids f r) (p : Grid)
    (hp' : ‖pos p‖ ≤ 10*r) (S : V) (hs : S.card = 3) (hp : ∀ c ∈ S, ∃ z, f z = c ∧ dist z (pos p) ≤ 2)
    (a b : C) (hab : a ≠ b) : ∃ g : Grid → K,
      (∀ u, |dist (pos u) (pos p) - r| < 4 →
        g u + g (p+p-u) = if a ∉ S ∧ b ∉ S then 1 else 0) ∧
      (∀ u v, dist (pos u) (pos v) ≤ 1 → |dist (pos u) (pos p) - r| < 4 →
        |dist (pos v) (pos p) - r| < 4 → eColor f a b u v + eColor f a b (p+p-u) (p+p-v) =
          g u + g v) := by
  let w (u : Grid) := pos u - pos p
  have hw (u : Grid) : pos p + w u = pos u := add_sub_cancel _ _
  have hn (u : Grid) : w (p+p-u) = -w u := by simp [w]; ring
  have hd (u : Grid) (h : |dist (pos u) (pos p) - r| < 4) : Far r (w u) := by
    rwa [dist_eq_norm] at h
  by_cases hav : a ∉ S ∧ b ∉ S
  · let k (x : ℂ) := label a b (f (pos p + x))
    have hk : Compatible r k := compatible hr hf hp' hs hp hab hav.1 hav.2
    have hcross (u v : Grid) : eColor f a b u v = crossing (k (w u)) (k (w v)) := by
      simp only [k, hw, label_crossing hab, eColor]
    refine ⟨fun u => half k (w u), ?_, ?_⟩
    · intro u hu
      simp only [if_pos hav, hn]
      exact hk.odd (hd u hu)
    · intro u v huv hu hv
      rw [hcross, hcross, hn, hn]
      exact (hk.half_add (hd u hu) (hd v hv) (by simpa [w] using huv)).symm
  · have he (u v : Grid) (hu : Far r (w u)) (hv : Far r (w v)) : eColor f a b u v = 0 := by
      have h₁ := outside hr hf hp' hp hu
      have h₂ := outside hr hf hp' hp hv
      rw [hw] at h₁ h₂
      unfold eColor edge
      apply if_neg
      grind
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro u hu
      rw [if_neg hav, zero_add]
    · intro u v huv hu hv
      rw [he u v (hd u hu) (hd v hv), he _ _ (hn u ▸ (hd u hu).neg) (hn v ▸ (hd v hv).neg)]

end
end Near508
