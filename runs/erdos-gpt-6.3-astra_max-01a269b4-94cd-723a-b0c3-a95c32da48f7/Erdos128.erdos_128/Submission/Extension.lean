import Submission.Rounding
import Mathlib.Algebra.Order.Pi

/-! An extension inequality for partial selections in a hypothetical counterexample.
This gives the sharp bound when some independent set has two fifths of the vertices.
The use of a large independent set is inspired by Razborov, arXiv:2104.09406. -/

open Finset
open scoped Classical
noncomputable section
namespace Erdos128
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {w x y z : V → ℝ}

lemma E_zero_of_le (hx : 0 ≤ x) (h : x ≤ y) (he : E G y y = 0) : E G x x = 0 :=
  le_antisymm ((E_le G hx hx h h).trans he.le) (E_pos G hx hx)

lemma E_sum (G : SimpleGraph V) (x y : V → ℝ) :
    E G (x + y) (x + y) = E G x x + 2 * E G y x + E G y y := by
  rw [E_add_left, E_add_right, E_add_right, E_comm G x y]; ring

lemma E_upper {a : ℝ} (hx : 0 ≤ x) (h : ∀ i, x i ≠ 0 → nb G y i ≤ a) :
    E G x y ≤ mass x * a := by
  unfold E mass; rw [sum_mul]
  apply sum_le_sum; intro i _
  by_cases hi : x i = 0
  · simp [hi]
  exact mul_le_mul_of_nonneg_left (h i hi) (hx i)

lemma nonempty_of_mass (h : 0 < mass x) : Nonempty V := by
  by_contra hn
  have : IsEmpty V := not_nonempty_iff.mp hn
  simp [mass] at h

lemma max_ge_mean {a : ℝ} (f : V → ℝ) (hx : 0 ≤ x) (hm : 0 < mass x)
    (h : mass x * a ≤ ∑ i, x i * f i) : ∃ i, a ≤ f i := by
  have := nonempty_of_mass hm
  obtain ⟨i, -, hi⟩ := exists_max_image univ f univ_nonempty
  refine ⟨i, le_of_mul_le_mul_left (h.trans ?_) hm⟩
  unfold mass; rw [sum_mul]
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi j (mem_univ _)) (hx j)

lemma min_le_mean {a : ℝ} (f : V → ℝ) (hx : 0 ≤ x) (hm : 0 < mass x)
    (h : ∑ i, x i * f i ≤ mass x * a) : ∃ i, f i ≤ a := by
  obtain ⟨i, hi⟩ := max_ge_mean (a := -a) (fun i => -f i) hx hm (by simpa [mul_neg])
  exact ⟨i, neg_le_neg_iff.mp hi⟩

/-- A neighborhood has either enough mass in `z`, or enough savings there to
compensate the edge cost of completing it to mass `h`. -/
lemma saving_neighborhood {m h : ℝ} (hx : 0 ≤ x) (hm : mass x = m) (hp : 0 < m)
    (hz : 0 ≤ z) (hs : mass z = 2 * h)
    (hcost : ∀ i, z i ≠ 0 → h ≤ nb G x i ∧ 2 * nb G x i ≤ m) :
    ∃ i, 2 * E G (near G z i) x + 2 * h * (h - nb G z i) ≤ m * nb G z i := by
  let f := fun j => z j * (m + 2 * h - 2 * nb G x j)
  have h₁ : mass z * (m * h) ≤ E G f x := by
    unfold E mass; rw [sum_mul]
    apply sum_le_sum; intro j _; dsimp only [f]
    by_cases hj : z j = 0
    · simp [hj]
    obtain ⟨hu, hv⟩ := hcost j hj
    rw [mul_assoc]; apply mul_le_mul_of_nonneg_left _ (hz j)
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
  have h₂ : mass x * (2 * h ^ 2) ≤ ∑ i, x i * nb G f i := by
    change _ ≤ E G x f
    rw [← E_comm G f x] -- use the symmetry of the edge sum
    rw [hm, ← show mass z * (m * h) = m * (2 * h ^ 2) by rw [hs]; ring]
    exact h₁
  obtain ⟨i, hi⟩ := max_ge_mean (nb G f) hx (by linarith) h₂
  have he : nb G f i = (m + 2 * h) * nb G z i - 2 * E G (near G z i) x := by
    rw [nb, nb, E, mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl; intro j _
    simp only [f, near]; split <;> ring
  exact ⟨i, by linarith⟩

/-- The extension step with a light reserve of twice the missing mass. -/
lemma extend_reserve {m h : ℝ} (b : Bad G w) (hx : 0 ≤ x)
    (hm : mass x = m) (hp : 0 < m) (hh : 0 ≤ h) (hhm : h + m = 5)
    (hz : 0 ≤ z) (hz' : z ≤ w - x) (hs : mass z = 2 * h)
    (hcost : ∀ i, z i ≠ 0 → h ≤ nb G x i ∧ 2 * nb G x i ≤ m) :
    4 < E G x x + m * h := by
  obtain ⟨i, hi⟩ := saving_neighborhood hx hm hp hz hs hcost
  let t := near G z i
  have ht : 0 ≤ t := near_pos G hz i
  have ht' : t ≤ z := near_le G hz i
  have hte : E G t t = 0 := E_near b.cf z i
  change 2 * E G t x + 2 * h * (h - mass t) ≤ m * mass t at hi
  by_cases h₁ : h ≤ mass t
  · obtain ⟨u, hu, hut, hum⟩ := trim ht hh h₁
    have hue := E_zero_of_le hu hut hte
    have hl : E G u x ≤ mass u * (m/2) := by
      apply E_upper hu; intro j hj
      have hju : z j ≠ 0 := ne_of_gt ((lt_of_le_of_ne (hu j) (Ne.symm hj)).trans_le
        ((hut.trans ht') j))
      linarith [(hcost j hju).2]
    have hu' : x + u ≤ w := add_comm x u ▸ (le_sub_iff_add_le.mp (hut.trans (ht'.trans hz')))
    have hh₁ := b.dense (x + u) (add_nonneg hx hu) hu' (by rw [mass_add]; linarith)
    rw [E_sum, hue] at hh₁
    rw [hum] at hl; linarith
  · obtain ⟨u, hu, hut, hum⟩ := trim (sub_nonneg.mpr ht') (sub_nonneg.mpr (not_le.mp h₁).le)
      (by rw [mass_sub, hs]; linarith : h - mass t ≤ mass (z - t))
    have huz : u ≤ z := hut.trans (sub_le_self _ ht)
    have hl : E G u x ≤ mass u * (m/2) := by
      apply E_upper hu; intro j hj
      have hju : z j ≠ 0 := ne_of_gt ((lt_of_le_of_ne (hu j) (Ne.symm hj)).trans_le (huz j))
      linarith [(hcost j hju).2]
    have htu : t + u ≤ z := by rw [add_comm]; exact le_sub_iff_add_le.mp hut
    have hu' : x + (t + u) ≤ w := by rw [add_comm]; exact le_sub_iff_add_le.mp (htu.trans hz')
    have hh₁ := b.dense _ (add_nonneg hx (add_nonneg ht hu)) hu' (by simp only [mass_add]; linarith)
    rw [E_sum, E_add_left, E_sum, hte] at hh₁
    have h₃ := E_bound G hu hu
    have h₄ := E_bound G hu ht
    rw [hum] at h₃ h₄ hl
    nlinarith only [hi, hh₁, hl, h₃, h₄, sq_nonneg (h - mass t)]

/-- Adding mass of small marginal cost decreases the potential
`E G x x + (mass x) * (5 - mass x)`. -/
lemma extension_aux (b : Bad G w) (hx : 0 ≤ x) (hw : x ≤ w)
    (h₀ : 15 / 4 ≤ mass x) (h₁ : mass x ≤ 5)
    (hα : ∀ s : Set V, G.IsIndepSet s → mass (pick w s) ≤ mass x) :
    4 < E G x x + mass x * (5 - mass x) := by
  induction hn : (univ.filter fun i => x i < w i).card using Nat.strong_induction_on
      generalizing x with
  | h n ih =>
    by_cases hm : 5 ≤ mass x
    · rw [le_antisymm h₁ hm]; simpa using b.dense x hx hw hm
    by_cases cheap : ∃ i, x i < w i ∧ nb G x i < 5 - mass x
    · obtain ⟨i, hi, hd⟩ := cheap
      let a := min (w i - x i) (5 - mass x)
      have ha : 0 < a := lt_min (sub_pos.mpr hi) (sub_pos.mpr (not_le.mp hm))
      have ha₁ : a ≤ w i - x i := min_le_left _ _
      have ha₂ : a ≤ 5 - mass x := min_le_right _ _
      let y := x + atom i a
      have hy : 0 ≤ y := add_nonneg hx (atom_pos i ha.le)
      have hy' : y ≤ w := by
        intro j; simp only [y, atom, Pi.add_apply]
        by_cases h : i = j
        · subst j; simp; linarith
        · simpa [h] using hw j
      have hmy : mass y = mass x + a := by simp [y]
      have hr : 4 < E G y y + mass y * (5 - mass y) := by
        by_cases h : 5 ≤ mass y
        · have he : mass y = 5 := by linarith
          rw [he]; simpa using b.dense y hy hy' h
        have he : a = w i - x i := by
          rcases min_choice (w i - x i) (5 - mass x) with u|u
          · exact u
          · change a = _ at u; linarith
        have hss : (univ.filter fun j => y j < w j) ⊂ (univ.filter fun j => x j < w j) := by
          refine ⟨?_, ?_⟩
          · intro j hj
            have hxy : x ≤ y := le_add_of_nonneg_right (atom_pos _ ha.le)
            exact mem_filter.mpr ⟨mem_univ _, (hxy j).trans_lt (mem_filter.mp hj).2⟩
          · intro hs
            have hj := (mem_filter.mp (hs (mem_filter.mpr ⟨mem_univ i, hi⟩))).2
            simp [y, atom, he] at hj
        have hl := card_lt_card hss
        rw [hn] at hl
        refine ih _ hl hy hy' (by linarith) (by linarith) (fun s hs => (hα s hs).trans ?_) rfl
        linarith
      rw [hmy, show y = x + atom i a from rfl, E_sum, E_atom_left, E_atom_left,
        nb_atom_self] at hr
      nlinarith only [hr, mul_le_mul_of_nonneg_left (show 2 * nb G x i ≤ 2 * mass x - 5
        by linarith) ha.le, sq_nonneg a]
    let s : Set V := {i | mass x < 2 * nb G x i}
    have hsi : G.IsIndepSet s := by
      intro i hi j hj _ hij
      change mass x < 2 * nb G x i at hi
      change mass x < 2 * nb G x j at hj
      linarith [nb_pair_le b.cf hx hij]
    let y := pick (w - x) sᶜ
    have hy : 0 ≤ y := pick_pos (sub_nonneg.mpr hw) _
    have hy' : y ≤ w - x := pick_le (sub_nonneg.mpr hw) _
    have hp : w - x ≤ pick w s + y := by
      intro j
      have hh : 0 ≤ x j := hx j
      by_cases hs : j ∈ s <;> simp [y, pick, hs, hh]
    have ht := mass_le hp
    rw [mass_sub, mass_add, b.total] at ht
    obtain ⟨z, hz, hz', hzs⟩ := trim hy (a := 2 * (5 - mass x)) (by linarith)
      (by linarith [hα s hsi])
    refine extend_reserve b hx rfl (by linarith) (by linarith) (by ring)
      hz (hz'.trans hy') hzs ?_
    intro i hi
    have hip := lt_of_le_of_ne (show 0 ≤ z i from hz i) (Ne.symm hi)
    have he : 0 < w i - x i := hip.trans_le ((hz'.trans hy') i)
    constructor
    · exact le_of_not_gt fun h => cheap ⟨i, sub_pos.mp he, h⟩
    · by_contra! h
      have his : i ∈ s := h
      have hi' : 0 < y i := hip.trans_le (hz' i)
      simp [y, pick, his] at hi'

/-- Any independent set in a hypothetical counterexample has mass less than four. -/
theorem Bad.independent (b : Bad G w) (s : Set V) (hs : G.IsIndepSet s) :
    mass (pick w s) < 4 := by
  by_contra! h
  let u := univ.filter (fun S : Set V => G.IsIndepSet S)
  have hsu : s ∈ u := mem_filter.mpr ⟨mem_univ _, hs⟩
  obtain ⟨t, ht, hm⟩ := exists_max_image u (fun S => mass (pick w S)) ⟨s, hsu⟩
  have hm' : ∀ S : Set V, G.IsIndepSet S → mass (pick w S) ≤ mass (pick w t) :=
    fun S hS => hm S (mem_filter.mpr ⟨mem_univ _, hS⟩)
  have hti : G.IsIndepSet t := (mem_filter.mp ht).2
  have he : E G (pick w t) (pick w t) = 0 := by
    apply E_eq_zero; intro i j hij hi
    have hit : i ∈ t := by by_contra hn; simp [pick, hn] at hi
    have hjt : j ∉ t := fun h => hti hit h hij.ne hij
    simp [pick, hjt]
  have h₀ := h.trans (hm' s hs)
  have h₁ : mass (pick w t) < 5 := by
    by_contra! hg
    linarith [b.dense _ (pick_pos b.pos t) (pick_le b.pos t) hg]
  have h₂ := extension_aux b (pick_pos b.pos t) (pick_le b.pos t) (by linarith) h₁.le hm'
  nlinarith only [h₀, h₂, he, sq_nonneg (mass (pick w t) - 4)]

lemma Bad.degree (b : Bad G w) (i : V) : nb G w i < 4 := by
  simpa [mass, pick, nb] using
    b.independent _ (G.isIndepSet_neighborSet_of_triangleFree b.cf i)

lemma Bad.extension (b : Bad G w) (hx : 0 ≤ x) (hw : x ≤ w)
    (h₀ : 4 ≤ mass x) (h₁ : mass x ≤ 5) :
    4 < E G x x + mass x * (5 - mass x) :=
  extension_aux b hx hw (by linarith) h₁ fun s hs => (b.independent s hs).le.trans h₀

end Erdos128
