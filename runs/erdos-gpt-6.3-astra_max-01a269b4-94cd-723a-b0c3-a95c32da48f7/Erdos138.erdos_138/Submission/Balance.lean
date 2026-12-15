import Mathlib

/-!
# Near-balanced coloring of a hypergraph

We count partial colorings that satisfy all constraints on the edges contained in their
current domain. The extension factor is `5/3`, and the cost of a forbidden pattern on an
edge of size `q` will be controlled by `(9/10)^q`. Only the sum of these costs at each
vertex needs to be small; the number of vertices need not be bounded.
-/

namespace E138
open Finset Filter

namespace Balance

/-! ## Summing the costs of the incident edges -/

/-- The polynomial times geometric tail is small on *any* finite set of large sizes. -/
lemma tail_bound (p : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ T : Finset ℕ, (∀ q ∈ T, B ≤ q) →
      ∑ q ∈ T, ((q + 1 : ℕ) : ℝ)^p * (19/20 : ℝ)^q ≤ 1/10 := by
  have hs : Summable (fun q : ℕ => ((q + 1 : ℕ) : ℝ)^p * (19/20 : ℝ)^q) := by
    have h := summable_pow_mul_geometric_of_norm_lt_one p (r := (19/20 : ℝ)) (by norm_num)
    refine (((summable_nat_add_iff 1).mpr h).mul_right (20/19)).congr fun q => ?_
    rw [pow_succ]
    ring
  obtain ⟨S, hS⟩ := summable_iff_vanishing.mp hs (Set.Iio (1/10 : ℝ))
    (Iio_mem_nhds (by norm_num))
  refine ⟨S.sup id + 1, by omega, fun T hT => le_of_lt (hS T ?_)⟩
  exact disjoint_left.mpr fun q hq hq' => (le_sup (f := id) hq').not_gt (hT q hq)

/-- The extra degree factor at the final size fits within the exponential slack. -/
lemma exceptional_bound {D K n : ℕ} (hK : 100000 * (D + 1) ≤ K) (q : ℕ) :
    ((if q = K*n then 2^(2*n*(D+1)) else 1 : ℕ) : ℝ) ≤ (19/18 : ℝ)^q := by
  split_ifs with he
  · subst q
    push_cast
    have hpow : 16 * (2 * n * (D+1)) ≤ K * n := calc
      _ = (32 * (D+1)) * n := by ring
      _ ≤ _ := Nat.mul_le_mul_right n (by omega)
    calc
      _ ≤ ((19/18 : ℝ)^16)^(2*n*(D+1)) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) hpow
  · rw [Nat.cast_one]
    exact one_le_pow₀ (by norm_num)

/-- Apply the tail estimate to a family `A` of edges through a given vertex. -/
lemma incident_bound (D : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ {K n : ℕ} {V : Type} (A : Finset (Finset V)),
      100000 * (D+1) ≤ K → (∀ e ∈ A, B ≤ #e) →
      (∀ q : ℕ, #{e ∈ A | #e = q} ≤
        (q+1)^(100*(D+1)) * (if q = K*n then 2^(2*n*(D+1)) else 1)) →
      ∑ e ∈ A, (9/10 : ℝ)^#e ≤ 1/10 := by
  obtain ⟨B, hB, hT⟩ := tail_bound (100 * (D+1))
  refine ⟨B, hB, ?_⟩
  intro K n V A hK hsize hdeg
  have hA : ∀ e ∈ A, #e ∈ A.image card := fun _ he => mem_image_of_mem _ he
  rw [← sum_fiberwise_of_maps_to' hA (fun q => (9/10 : ℝ)^q)]
  refine le_trans ?_ (hT (A.image card) ?_)
  · refine sum_le_sum fun q _ => ?_
    rw [sum_const, nsmul_eq_mul]
    have hm : (#{e ∈ A | #e = q} : ℝ) ≤ ((q+1 : ℕ) : ℝ)^(100*(D+1)) *
        ((if q = K*n then 2^(2*n*(D+1)) else 1 : ℕ) : ℝ) := by exact_mod_cast hdeg q
    calc
      _ ≤ ((q+1 : ℕ) : ℝ)^(100*(D+1)) * (19/18 : ℝ)^q * (9/10 : ℝ)^q := by
        refine mul_le_mul_of_nonneg_right (hm.trans ?_) (by positivity)
        exact mul_le_mul_of_nonneg_left (exceptional_bound hK q) (by positivity)
      _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num
  · intro q hq
    obtain ⟨e, he, rfl⟩ := mem_image.mp hq
    exact hsize e he

/-! ## Partial colorings and forbidden patterns

A subset records the vertices colored `1`. On a domain `s`, only the constraints on
edges `e ⊆ s` are imposed.
-/

variable {V : Type}

/-- Subsets that are too small to be a color class on the edge `e`. -/
def thin (e : Finset V) : Finset (Finset V) :=
  {x ∈ e.powerset | 16 * #x < #e}

/-- Weighting a subset by `(6/5)^#e * (1/4)^#x` gives each thin subset weight
at least one, while the total weight is `(3/2)^#e`. -/
lemma card_thin (e : Finset V) : (#(thin e) : ℝ) ≤ (3/2 : ℝ)^#e := by
  calc
    _ = ∑ x ∈ e.powerset, if 16 * #x < #e then (1 : ℝ) else 0 := by simp [thin]
    _ ≤ ∑ x ∈ e.powerset, (6/5 : ℝ)^#e * (1/4 : ℝ)^#x := by
      refine sum_le_sum fun x _ => ?_
      split_ifs with h
      · have h4 : (4 : ℝ)^#x ≤ (6/5 : ℝ)^#e := calc
          _ ≤ ((6/5 : ℝ)^16)^#x := pow_le_pow_left₀ (by norm_num) (by norm_num) _
          _ ≤ _ := by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) h.le
        calc
          1 = (4 : ℝ)^#x * (1/4 : ℝ)^#x := by rw [← mul_pow]; norm_num
          _ ≤ _ := mul_le_mul_of_nonneg_right h4 (by positivity)
      · positivity
    _ = _ := by
      have hsum : ∑ x ∈ e.powerset, (1/4 : ℝ)^#x = (1/4 + 1 : ℝ)^#e := by
        simpa only [one_pow, mul_one] using sum_pow_mul_eq_add_pow (1/4 : ℝ) 1 e
      rw [← mul_sum, hsum, ← mul_pow]
      norm_num

variable [DecidableEq V]

/-- A pattern is forbidden if either color class is thin. -/
def forbidden (e : Finset V) : Finset (Finset V) :=
  thin e ∪ (thin e).image (e \ ·)

lemma card_forbidden (e : Finset V) : (#(forbidden e) : ℝ) ≤ 2 * (3/2 : ℝ)^#e := by
  have h : #(forbidden e) ≤ 2 * #(thin e) := by
    rw [two_mul]
    exact (card_union_le _ _).trans (add_le_add_right card_image_le _)
  calc
    _ ≤ 2 * (#(thin e) : ℝ) := by exact_mod_cast h
    _ ≤ _ := mul_le_mul_of_nonneg_left (card_thin e) (by norm_num)

lemma counts_of_allowed {e x : Finset V} (h : e ∩ x ∉ forbidden e) :
    #e ≤ 16 * #(e ∩ x) ∧ #e ≤ 16 * #(e \ x) := by
  constructor
  · by_contra! hl
    exact h <| mem_union.mpr <| Or.inl <| mem_filter.mpr ⟨mem_powerset.mpr inter_subset_left, hl⟩
  · by_contra! hl
    exact h <| mem_union.mpr <| Or.inr <| mem_image.mpr
      ⟨e \ x, mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset, hl⟩, sdiff_sdiff_self_left e x⟩

/-- Admissible partial colorings of `s` for the constraints indexed by `E`. -/
def good (E : Finset (Finset V)) (s : Finset V) : Finset (Finset V) :=
  {x ∈ s.powerset | ∀ e ∈ E, e ⊆ s → e ∩ x ∉ forbidden e}

lemma mem_good {E : Finset (Finset V)} {s x : Finset V} :
    x ∈ good E s ↔ x ⊆ s ∧ ∀ e ∈ E, e ⊆ s → e ∩ x ∉ forbidden e := by
  simp only [good, mem_filter, mem_powerset]

lemma empty_mem_good (E : Finset (Finset V)) : ∅ ∈ good E ∅ := by
  refine mem_good.mpr ⟨Subset.rfl, fun e _ he => ?_⟩
  have : e = ∅ := subset_empty.mp he
  simp [this, forbidden, thin]

lemma good_restrict {E : Finset (Finset V)} {s t x : Finset V}
    (hx : x ∈ good E s) (ht : t ⊆ s) : t ∩ x ∈ good E t := by
  refine mem_good.mpr ⟨inter_subset_left, fun e he het => ?_⟩
  rw [← inter_assoc, inter_eq_left.mpr het]
  exact (mem_good.mp hx).2 e he (het.trans ht)

/-! ## Counting extensions at a single vertex -/

/-- Colorings that can be charged to an edge: a forbidden pattern on that edge,
together with a good coloring of the remaining vertices. -/
def blocked (E : Finset (Finset V)) (s e : Finset V) : Finset (Finset V) :=
  (forbidden e ×ˢ good E (s \ e)).image fun p => p.1 ∪ p.2

lemma sdiff_subset_erase (s : Finset V) {e : Finset V} {v : V} (h : v ∈ e) :
    s \ e ⊆ s.erase v :=
  subset_erase.mpr ⟨sdiff_subset, fun h' => (mem_sdiff.mp h').2 h⟩

/-- An extension of a good coloring either stays good or can be charged to an
edge through the new vertex `v`. -/
lemma extension_mem {E : Finset (Finset V)} {s x : Finset V} {v : V}
    (hx : x ⊆ s) (hprev : s.erase v ∩ x ∈ good E (s.erase v)) :
    x ∈ good E s ∪ {e ∈ E | v ∈ e ∧ e ⊆ s}.biUnion (blocked E s) := by
  rw [mem_union]
  by_cases hg : ∀ e ∈ E, e ⊆ s → e ∩ x ∉ forbidden e
  · exact Or.inl (mem_good.mpr ⟨hx, hg⟩)
  right
  push Not at hg
  obtain ⟨e, he, hes, hbad⟩ := hg
  have hv : v ∈ e := by
    by_contra hne
    have hsub := subset_erase.mpr ⟨hes, hne⟩
    have h := (mem_good.mp hprev).2 e he hsub
    rw [← inter_assoc, inter_eq_left.mpr hsub] at h
    exact h hbad
  have hsub := sdiff_subset_erase s hv
  have hrest := good_restrict hprev hsub
  rw [← inter_assoc, inter_eq_left.mpr hsub] at hrest
  refine mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨he, hv, hes⟩, ?_⟩
  refine mem_image.mpr ⟨(e ∩ x, (s \ e) ∩ x), mem_product.mpr ⟨hbad, hrest⟩, ?_⟩
  simp only [← union_inter_distrib_right, union_sdiff_of_subset hes, inter_eq_right.mpr hx]

/-- Both the choice of color at `v` and the old coloring can be recovered by restriction. -/
lemma recover_extension {a b s : Finset V} {v : V} (ha : a ⊆ {v}) (hb : b ⊆ s.erase v) :
    {v} ∩ (a ∪ b) = a ∧ s.erase v ∩ (a ∪ b) = b := by
  have hd : Disjoint ({v} : Finset V) (s.erase v) := by simp
  constructor
  · rw [inter_union_distrib_left, inter_eq_right.mpr ha,
      disjoint_iff_inter_eq_empty.mp (hd.mono_right hb), union_empty]
  · rw [inter_union_distrib_left, inter_eq_right.mpr hb,
      disjoint_iff_inter_eq_empty.mp (hd.symm.mono_right ha), empty_union]

/-- Count the two extensions of every previously good coloring and use the union
bound for all the newly violated constraints. -/
lemma extension_count (E : Finset (Finset V)) {s : Finset V} {v : V} (hv : v ∈ s) :
    2 * #(good E (s.erase v)) ≤ #(good E s) +
      ∑ e ∈ E with v ∈ e ∧ e ⊆ s, #(forbidden e) * #(good E (s \ e)) := by
  let I := {e ∈ E | v ∈ e ∧ e ⊆ s}
  calc
    _ = #(({v} : Finset V).powerset ×ˢ good E (s.erase v)) := by simp
    _ ≤ #(good E s ∪ I.biUnion (blocked E s)) := by
      refine card_le_card_of_injOn (fun p => p.1 ∪ p.2) ?_ ?_
      · intro p hp
        obtain ⟨ha, hb⟩ := mem_product.mp hp
        have ha' := mem_powerset.mp ha
        have hb' := (mem_good.mp hb).1
        refine extension_mem (v := v) ?_ ?_
        · exact union_subset (ha'.trans (singleton_subset_iff.mpr hv))
            (hb'.trans (erase_subset _ _))
        · rwa [(recover_extension ha' hb').2]
      · refine Set.LeftInvOn.injOn (f₁' := fun x => ({v} ∩ x, s.erase v ∩ x)) ?_
        intro p hp
        obtain ⟨ha, hb⟩ := mem_product.mp hp
        have h := recover_extension (mem_powerset.mp ha) (mem_good.mp hb).1
        exact Prod.ext h.1 h.2
    _ ≤ _ := by
      refine (card_union_le _ _).trans (add_le_add_right (card_biUnion_le.trans ?_) _)
      refine sum_le_sum fun e _ => ?_
      rw [← card_product]
      exact card_image_le

/-! ## Growth by induction on the domain -/

/-- The count at `s` dominates the count at every subdomain with a factor `5/3`
for each additional vertex. -/
def Grows (E : Finset (Finset V)) (s : Finset V) : Prop :=
  ∀ t ⊆ s, (5/3 : ℝ)^(#s - #t) * #(good E t) ≤ #(good E s)

/-- To bound the charge to `e`, use growth on the previous domain to replace the
count off `e` by the previous count, saving a factor `(5/3)^(#e - 1)`. -/
lemma charge_le {E : Finset (Finset V)} {s e : Finset V} {v : V}
    (hv : v ∈ e) (hes : e ⊆ s) (ih : Grows E (s.erase v)) :
    (#(forbidden e) : ℝ) * #(good E (s \ e)) ≤
      2 * ((5/3 : ℝ) * #(good E (s.erase v))) * (9/10 : ℝ)^#e := by
  have h : (5/3 : ℝ)^#e * #(good E (s \ e)) ≤ (5/3 : ℝ) * #(good E (s.erase v)) := by
    have hdiff : #e = #(s.erase v) - #(s \ e) + 1 := by
      rw [card_erase_of_mem (hes hv), card_sdiff_of_subset hes]
      have hle := card_le_card hes
      have hpos : 0 < #e := card_pos.mpr ⟨v, hv⟩
      omega
    rw [hdiff, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (ih _ (sdiff_subset_erase s hv)) (by norm_num)
  calc
    _ ≤ 2 * (3/2 : ℝ)^#e * #(good E (s \ e)) :=
      mul_le_mul_of_nonneg_right (card_forbidden e) (by positivity)
    _ = 2 * ((5/3 : ℝ)^#e * #(good E (s \ e))) * (9/10 : ℝ)^#e := by
      rw [show (3/2 : ℝ) = 5/3 * (9/10) by norm_num, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)

/-- The incident-edge bound limits the total charge to one third of the previous
count, leaving an extension factor of `2 - 1/3 = 5/3`. -/
lemma extension_factor {E : Finset (Finset V)} {s : Finset V} {v : V} (hv : v ∈ s)
    (hw : ∑ e ∈ E with v ∈ e, (9/10 : ℝ)^#e ≤ 1/10) (ih : Grows E (s.erase v)) :
    (5/3 : ℝ) * #(good E (s.erase v)) ≤ #(good E s) := by
  let I := {e ∈ E | v ∈ e ∧ e ⊆ s}
  have hI : ∑ e ∈ I, (9/10 : ℝ)^#e ≤ 1/10 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (by intros; positivity)) hw
    exact monotone_filter_right E fun _ _ h => h.1
  have hrec : 2 * (#(good E (s.erase v)) : ℝ) ≤ (#(good E s) : ℝ) +
      ∑ e ∈ I, (#(forbidden e) : ℝ) * #(good E (s \ e)) := by
    exact_mod_cast extension_count E hv
  have hsum : ∑ e ∈ I, (#(forbidden e) : ℝ) * #(good E (s \ e)) ≤
      2 * ((5/3 : ℝ) * #(good E (s.erase v))) * (1/10) := by
    calc
      _ ≤ ∑ e ∈ I, 2 * ((5/3 : ℝ) * #(good E (s.erase v))) * (9/10 : ℝ)^#e := by
        refine sum_le_sum fun e he => ?_
        obtain ⟨_, hve, hes⟩ := mem_filter.mp he
        exact charge_le hve hes ih
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left hI (by positivity)
  linarith only [hrec, hsum]

lemma growth {E : Finset (Finset V)}
    (hw : ∀ v : V, ∑ e ∈ E with v ∈ e, (9/10 : ℝ)^#e ≤ 1/10) (s : Finset V) : Grows E s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro t ht
    by_cases heq : t = s
    · simp [heq]
    have hst := Finset.ssubset_iff_subset_ne.mpr ⟨ht, heq⟩
    obtain ⟨v, hv, hvt⟩ := exists_of_ssubset hst
    have hp := ih (s.erase v) (erase_ssubset hv)
    have hdiff : #s - #t = #(s.erase v) - #t + 1 := by
      rw [card_erase_of_mem hv]
      have hlt := card_lt_card hst
      omega
    rw [hdiff, pow_succ', mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hp t (subset_erase.mpr ⟨ht, hvt⟩)) (by norm_num)).trans
      (extension_factor hv (hw v) hp)

/-- A good coloring exists on the finite union of the edges. Give all vertices
outside that union color `0`. -/
lemma exists_coloring (E : Finset (Finset V))
    (hw : ∀ v : V, ∑ e ∈ E with v ∈ e, (9/10 : ℝ)^#e ≤ 1/10) :
    ∃ c : V → Fin 2, ∀ e ∈ E, ∀ a : Fin 2, #e ≤ 16 * #{v ∈ e | c v = a} := by
  let s := E.biUnion id
  have h0 : 0 < (#(good E ∅) : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨∅, empty_mem_good E⟩)
  have hpos : 0 < (#(good E s) : ℝ) :=
    lt_of_lt_of_le (mul_pos (pow_pos (by norm_num) _) h0) (growth hw s ∅ (empty_subset _))
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  refine ⟨fun v => if v ∈ x then 1 else 0, ?_⟩
  intro e he a
  have hes : e ⊆ s := subset_biUnion_of_mem id he
  obtain ⟨ho, hz⟩ := counts_of_allowed ((mem_good.mp hx).2 e he hes)
  fin_cases a
  · simpa [filter_notMem_eq_sdiff] using hz
  · simpa [filter_mem_eq_inter] using ho

end Balance

/-- A two-coloring with at least a sixteenth of each edge in each color class,
under the stated uniform degree bound by edge size. -/
theorem balanced_family (D : ℕ) :
    ∃ B : ℕ, 1 ≤ B ∧ ∀ K : ℕ, 100000 * (D+1) ≤ K →
    ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [DecidableEq V] (E : Finset (Finset V)),
    (∀ e ∈ E, B ≤ #e ∧ #e ≤ K*n) →
    (∀ v : V, ∀ q : ℕ, #{e ∈ E | v ∈ e ∧ #e = q} ≤
       (q+1)^(100*(D+1)) * (if q=K*n then 2^(2*n*(D+1)) else 1)) →
    ∃ c : V → Fin 2, ∀ e ∈ E, ∀ a : Fin 2, #e ≤ 16 * #{v ∈ e | c v = a} := by
  obtain ⟨B, hB, hinc⟩ := Balance.incident_bound D
  refine ⟨B, hB, ?_⟩
  intro K hK
  refine Eventually.of_forall ?_
  intro n V _ E hsize hdeg
  refine Balance.exists_coloring E fun v => ?_
  refine hinc (n := n) _ hK ?_ ?_
  · exact fun e he => (hsize e (mem_filter.mp he).1).1
  · intro q
    rw [filter_filter]
    exact hdeg v q

end E138
