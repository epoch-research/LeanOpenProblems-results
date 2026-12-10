import FormalConjecturesUtil

/-! # Extracting the two possible diagonal masks at a cyclic rank-four center

The combinatorics uses true dyad nonedges, not arbitrary missing colors on a rim.
The masks consist of stable angles only, and density rather than conullity is used.
-/

open Set Filter Real
open scoped Topology

namespace SquareCases9

variable {ι : Type*} [DecidableEq ι]

/-- Name the sole outsider at a non-full-rank center with a four-cycle. -/
theorem names_of_square (G : SimpleGraph (Fin 5)) (I : Finset (Fin 5))
    (hEnd : ∀ {i j}, G.Adj i j → i ∈ I) (hI : I ≠ Finset.univ)
    {a b c d : Fin 5} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) :
    ∃ e, e ∉ I ∧ I = {a,b,c,d} ∧ (∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e) := by
  have hs4 : ({a,b,c,d} : Finset (Fin 5)).card = 4 := by
    simp [hab.ne, hbc.ne, hcd.ne, hda.ne', hac, hbd]
  have hsub : ({a,b,c,d} : Finset (Fin 5)) ⊆ I := by
    simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
      And.intro (hEnd hab) ⟨hEnd hbc, hEnd hcd, hEnd hda⟩
  have hi : I.card < 5 := by
    simpa using Finset.card_lt_card (lt_of_le_of_ne (Finset.subset_univ I) hI)
  have hEq := Finset.eq_of_subset_of_card_le hsub (show I.card ≤ ({a,b,c,d} : Finset _).card by omega)
  obtain ⟨e, _, he⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := I) (t := Finset.univ)
    (by simpa using hi)
  have hcard : I.card = 4 := hEq ▸ hs4
  have hall : insert e I = Finset.univ := Finset.eq_univ_of_card _ (by
    rw [Finset.card_insert_of_notMem he, hcard]; decide)
  refine ⟨e,he,hEq.symm,fun i => ?_⟩
  have hi' : i ∈ insert e I := hall ▸ Finset.mem_univ _
  rw [← hEq] at hi'
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi'
  tauto

/-- On a stable rim where singleton central hues are impossible and all central
pairs must be nonedges, every list either uses the outsider or is a diagonal. -/
theorem classify (G : SimpleGraph ι) {a b c d e : ι}
    (enum : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (s : Finset ι) (hs : s.Nonempty) (hcard : s.card ≤ 2)
    (hOne : ∀ i, s = {i} → i = e)
    (hTT : ∀ i j, i ≠ j → s = {i,j} → ¬G.Adj i j) :
    e ∈ s ∨ s = {a,c} ∨ s = {b,d} := by
  by_cases he : e ∈ s
  · exact Or.inl he
  right
  have hc : s.card = 2 := by
    have hp := Finset.card_pos.mpr hs
    by_contra! hn
    obtain ⟨j,hj⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
    simp [hj, hOne j hj] at he
  obtain ⟨x,y,hxy,hs⟩ := Finset.card_eq_two.mp hc
  have hcent (z : ι) (hz : z ∈ s) : z = a ∨ z = b ∨ z = c ∨ z = d := by
    rcases enum z with h|h|h|h|h <;> grind
  have hx := hcent x (by simp [hs])
  have hy := hcent y (by simp [hs])
  have hn := hTT x y hxy hs
  have hn' : ¬G.Adj y x := fun h => hn h.symm
  have hsc : s = {y,x} := hs.trans (Finset.pair_comm _ _)
  grind

/-- The sixth-turn coordinates used here always run on all of `ℝ`, avoiding
any choice of arg across a seam. -/
noncomputable def wheel (t : ℝ) : Circle := Circle.exp (t * π / 3)

@[fun_prop] theorem continuous_wheel : Continuous wheel := by unfold wheel; fun_prop

theorem wheel_add (t u : ℝ) : wheel (t+u) = wheel t * wheel u := by
  unfold wheel
  rw [show (t + u) * π / 3 = t * π / 3 + u * π / 3 by ring, Circle.exp_add]

theorem add_six (t : ℝ) : wheel (t+6) = wheel t := by
  unfold wheel
  rw [show (t + 6) * π / 3 = t * π / 3 + 2 * π by ring, Circle.exp_add_two_pi]

theorem wheel_surjective : Function.Surjective wheel := by
  intro u
  obtain ⟨s,hs⟩ := Circle.exp_surjective u
  refine ⟨s * 3 / π, ?_⟩
  unfold wheel
  rw [show s * 3 / π * π / 3 = s by field_simp]
  exact hs

private theorem one_plus_norm : ‖(1 : ℂ) + (wheel 1 : ℂ)‖ = √3 := by
  have hre : (wheel 1 : ℂ).re = 1/2 := by
    rw [wheel, Circle.coe_exp, Complex.exp_ofReal_mul_I_re, one_mul, Real.cos_pi_div_three]
  apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
  rw [Complex.sq_norm, Complex.normSq_add, Complex.normSq_one,
    Complex.normSq_eq_norm_sq, Circle.norm_coe, Real.sq_sqrt (by norm_num)]
  simpa [hre] using (by norm_num : (1:ℝ)+1^2+2*(1/2)=3)

/-- The macro-points of consecutive slots trace the ENTIRE radius-sqrt(3) circle. -/
theorem macro_range (p : ℂ) :
    Set.range (fun t : ℝ => p + (wheel t : ℂ) + (wheel (t+1) : ℂ)) =
      Metric.sphere p (√3) := by
  have ht (t : ℝ) : p + (wheel t : ℂ) + (wheel (t+1) : ℂ) =
      p + (wheel t : ℂ) * (1 + (wheel 1 : ℂ)) := by
    rw [wheel_add, Circle.coe_mul]; ring
  simp_rw [ht]
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    apply Metric.mem_sphere.mpr
    rw [Complex.dist_eq]
    simp [one_plus_norm, Circle.norm_coe]
  · intro hx
    have hn : ‖x-p‖=√3 := by simpa only [Metric.mem_sphere, Complex.dist_eq] using hx
    have hu : ‖(x - p) / (1 + (wheel 1 : ℂ))‖ = 1 := by
      rw [norm_div, one_plus_norm, hn, div_self (by positivity)]
    obtain ⟨s,hs⟩ := wheel_surjective (⟨_,mem_sphere_zero_iff_norm.mpr hu⟩ : Circle)
    refine ⟨s,?_⟩
    change p + (wheel s : ℂ) * (1 + (wheel 1 : ℂ)) = x
    have he : (wheel s : ℂ) = (x-p) / (1 + (wheel 1 : ℂ)) := congrArg (fun z : Circle => (z:ℂ)) hs
    rw [he, div_mul_cancel₀]
    · abel
    · exact norm_ne_zero_iff.mp (one_plus_norm ▸ (by positivity : (√3 : ℝ) ≠ 0))

/-- A stable mask. Its open membership does NOT extend the classification to
the exceptional angles. -/
def mask {α : Type*} (S : Set ℝ) (L : ℝ → α) (m : α) := S ∩ {t | L t = m}

theorem mask_open {α : Type*} {S : Set ℝ} {L : ℝ → α} {m : α}
    (hS : IsOpen S) (hL : ∀ t ∈ S, ∀ᶠ r in 𝓝 t, L r = L t) : IsOpen (mask S L m) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨ht,ht'⟩
  filter_upwards [hS.mem_nhds ht, hL t ht] with r hr hr'
  exact ⟨hr,hr'.trans ht'⟩

theorem mask_periodic {α : Type*} {S : Set ℝ} {L : ℝ → α} {m : α}
    (hS : Function.Periodic (· ∈ S) 6) (hL : Function.Periodic L 6) :
    Function.Periodic (· ∈ mask S L m) 6 := by
  intro t
  change ((t+6 ∈ S) ∧ L (t+6) = m) = (t ∈ S ∧ L t = m)
  rw [show (t+6 ∈ S) = (t ∈ S) from hS t, hL t]

theorem stable_pair_dense {S : Set ℝ} (ho : IsOpen S) (hd : Dense S) :
    Dense {t | t ∈ S ∧ t+1 ∈ S} :=
  hd.inter_of_isOpen_left (hd.preimage (isOpenMap_add_right 1)) ho

theorem mask_hit {S : Set ℝ} {L : ℝ → Finset ι} {a b c d e : ι}
    (ho : IsOpen S) (hd : Dense S)
    (hclass : ∀ t ∈ S, e ∈ L t ∨ L t = {a,c} ∨ L t = {b,d})
    (hAdj : ∀ t ∈ S, t+1 ∈ S → Disjoint (L t) (L (t+1))) :
    Dense {t | t ∈ mask S L {a,c} ∨ t ∈ mask S L {b,d} ∨
      t+1 ∈ mask S L {a,c} ∨ t+1 ∈ mask S L {b,d}} := by
  apply (stable_pair_dense ho hd).mono
  rintro t ⟨ht, ht1⟩
  rcases hclass t ht with he|ha|hb
  · rcases hclass (t+1) ht1 with h'e|ha|hb
    · exact False.elim (Finset.disjoint_left.mp (hAdj t ht ht1) he h'e)
    · exact Or.inr (Or.inr (Or.inl ⟨ht1,ha⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨ht1,hb⟩))
  · exact Or.inl ⟨ht,ha⟩
  · exact Or.inr (Or.inl ⟨ht,hb⟩)

/-- In the single possible heavy-pair case each generic consecutive pair of slots
has one outsider and one heavy pair. All three are forbidden at the sum of the
two unit directions. The resulting closed two-hue cover extends to EVERY angle.
This lemma can also be used when neither heavy pair occurs. -/
theorem single_pair_circle {S : Set ℝ} {L : ℝ → Finset ι} {p : ℂ}
    {a b c d e : ι} (K : ι → Set ℂ)
    (enum : ∀ i, i = a ∨ i = b ∨ i = c ∨ i = d ∨ i = e)
    (hcov : ∀ x, ∃ i, x ∈ K i) (hK : ∀ i, IsClosed (K i))
    (ho : IsOpen S) (hd : Dense S)
    (hclass : ∀ t ∈ S, e ∈ L t ∨ L t = {a,c})
    (hAdj : ∀ t ∈ S, t+1 ∈ S → Disjoint (L t) (L (t+1)))
    (htip : ∀ t ∈ S, t+1 ∈ S → ∀ i ∈ L t ∪ L (t+1),
        p + (wheel t : ℂ) + (wheel (t+1) : ℂ) ∉ K i) :
    Metric.sphere p (√3) ⊆ K b ∪ K d := by
  let M (t : ℝ) := p + (wheel t : ℂ) + (wheel (t+1) : ℂ)
  have hgood {t : ℝ} (ht : t ∈ S) (h1 : t+1 ∈ S) : M t ∈ K b ∪ K d := by
    have hdis := Finset.disjoint_left.mp (hAdj t ht h1)
    have htriple : e ∈ L t ∪ L (t+1) ∧ a ∈ L t ∪ L (t+1) ∧ c ∈ L t ∪ L (t+1) := by
      rcases hclass t ht with he|ha <;> rcases hclass (t+1) h1 with he'|ha'
      · exact False.elim (hdis he he')
      · simp [ha',he]
      · simp [ha,he']
      · exact False.elim (hdis (show a ∈ L t by simp [ha]) (show a ∈ L (t+1) by simp [ha']))
    obtain ⟨i,hi⟩ := hcov (M t)
    have hbad : ∀ j, j ∈ L t ∪ L (t+1) → M t ∉ K j := htip t ht h1
    rcases enum i with rfl|rfl|rfl|rfl|rfl
    · exact False.elim (hbad _ htriple.2.1 hi)
    · exact Or.inl hi
    · exact False.elim (hbad _ htriple.2.2 hi)
    · exact Or.inr hi
    · exact False.elim (hbad _ htriple.1 hi)
  have hM : Continuous M := by dsimp [M]; fun_prop
  have hext : Set.univ ⊆ M ⁻¹' (K b ∪ K d) := by
    rw [← (stable_pair_dense ho hd).closure_eq]
    exact closure_minimal (fun t ⟨ht,h1⟩ => hgood ht h1) (((hK b).union (hK d)).preimage hM)
  rw [← macro_range p]
  rintro _ ⟨t,rfl⟩
  exact hext (mem_univ t)

omit [DecidableEq ι] in
/-- A finite closed cover with only `a,b` at `z` is an actual two-hue chart
about `z`. Useful when converting a stable pair into the Square13 hypothesis. -/
theorem chart_of_pair [Finite ι] (K : ι → Set ℂ) (hK : ∀ i, IsClosed (K i))
    (hcov : ∀ x, ∃ i, x ∈ K i) {a b : ι} {z : ℂ}
    (hpair : ∀ i, z ∈ K i → i = a ∨ i = b) : z ∈ interior (K a ∪ K b) := by
  have all : ∀ᶠ x in 𝓝 z, ∀ i, x ∈ K i → z ∈ K i := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : z ∈ K i
    · exact Eventually.of_forall (fun _ _ => hi)
    · filter_upwards [(hK i).isOpen_compl.mem_nhds hi] with x hx h'x
      exact False.elim (hx h'x)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [all] with x hx
  obtain ⟨i,hi⟩ := hcov x
  rcases hpair i (hx i hi) with rfl|rfl
  · exact Or.inl hi
  · exact Or.inr hi

end SquareCases9
