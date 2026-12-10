import Submission.EG184.Defs

/-!
# Cut calculus and expansion of a new layer

All cuts count oriented incidences, so the two orientations of an internal edge
are counted in `cut G S S`, but only one is counted across two disjoint shores.
The layer lemma does not require the ambient vertex type to be finite.
-/

open SimpleGraph

namespace EG184

variable {V : Type*}

theorem cut_eq_sum_nb (G : SimpleGraph V) (a b : Finset V) :
    cut G a b = ∑ x ∈ a, (nb G x b).card := by
  classical
  simp only [cut, nb, Finset.card_filter, Finset.sum_product]

theorem cut_comm (G : SimpleGraph V) (a b : Finset V) : cut G a b = cut G b a := by
  classical
  unfold cut
  apply Finset.card_nbij' Prod.swap Prod.swap
  · intro ⟨x,y⟩ h
    obtain ⟨hxy, he⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp hxy).symm, he.symm⟩
  · intro ⟨x,y⟩ h
    obtain ⟨hxy, he⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr (Finset.mem_product.mp hxy).symm, he.symm⟩
  · exact fun _ _ ↦ rfl
  · exact fun _ _ ↦ rfl

theorem cut_mono (G : SimpleGraph V) {a b c d : Finset V} (hac : a ⊆ c) (hbd : b ⊆ d) :
    cut G a b ≤ cut G c d := by
  classical
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.product_subset_product hac hbd))

open Classical in
theorem cut_split_left (G : SimpleGraph V) {a s : Finset V} (has : a ⊆ s) (t : Finset V) :
    cut G s t = cut G (s \ a) t + cut G a t := by
  classical
  simp only [cut_eq_sum_nb]
  exact (Finset.sum_sdiff has).symm

open Classical in
theorem cut_split_right (G : SimpleGraph V) {a s : Finset V} (has : a ⊆ s) (t : Finset V) :
    cut G t s = cut G t (s \ a) + cut G t a := by
  simpa only [cut_comm G t] using cut_split_left G has t

theorem cut_singleton (G : SimpleGraph V) (x : V) (s : Finset V) :
    cut G {x} s = (nb G x s).card := by simp [cut_eq_sum_nb]

theorem card_nb_le (G : SimpleGraph V) (x : V) (s : Finset V) : (nb G x s).card ≤ s.card := by
  classical
  exact Finset.card_filter_le ..

theorem le_cut_of_le_nb (G : SimpleGraph V) {a b : Finset V} {d : ℝ}
    (h : ∀ x ∈ a, d ≤ ((nb G x b).card : ℝ)) : d * a.card ≤ cut G a b := by
  classical
  rw [cut_eq_sum_nb, Nat.cast_sum]
  simpa [mul_comm] using Finset.sum_le_sum h

theorem ExpOn.mono_rate {G : SimpleGraph V} {s : Finset V} {a b : ℝ} (he : ExpOn G s b)
    (h : a ≤ b) : ExpOn G s a := fun t ht ↦
  (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans (he t ht)

open Classical in
/-- Orient the cut so that `a` contains the smaller number of old vertices. -/
private theorem layer_shore {G : SimpleGraph V} {s p : Finset V} (hsp : s ⊆ p)
    {α b M : ℝ} (hM : 0 < M) (hpM : (p.card : ℝ) ≤ M)
    (ha : 0 ≤ α) (haM : α ≤ M) (hb : 0 ≤ b) (hbM : b ≤ M)
    (he : ExpOn G s α) (hn : ∀ x ∈ p \ s, b ≤ ((nb G x s).card : ℝ))
    {a : Finset V} (hap : a ⊆ p) (hsmall : (s ∩ a).card ≤ (s \ (s ∩ a)).card) :
    α * b / (2*M) * (min a.card (p \ a).card : ℕ) ≤ cut G a (p \ a) := by
  classical
  let r := s ∩ a
  have hrs : r ⊆ s := Finset.inter_subset_left
  have hra : r ⊆ a := Finset.inter_subset_right
  have ht : s \ r ⊆ p \ a := by
    intro x hx
    obtain ⟨hxs, hxr⟩ := Finset.mem_sdiff.mp hx
    exact Finset.mem_sdiff.mpr ⟨hsp hxs, fun hxa ↦ hxr (Finset.mem_inter.mpr ⟨hxs,hxa⟩)⟩
  have hold := he r hrs
  rw [min_eq_left (show r.card ≤ (s \ r).card from hsmall)] at hold
  have hold' : α * r.card ≤ cut G r (p \ a) := hold.trans (by exact_mod_cast cut_mono G (fun ⦃_⦄ h ↦ h) ht)
  let c := α * b / (2*M)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hcM : c * M = α * b / 2 := by dsimp [c]; field_simp
  have hu : ((min a.card (p \ a).card : ℕ) : ℝ) ≤ a.card := by exact_mod_cast min_le_left _ _
  by_cases hv : b/2 ≤ (r.card : ℝ)
  · have hsize : (a.card : ℝ) ≤ M := (by exact_mod_cast Finset.card_le_card hap : (a.card : ℝ) ≤ p.card).trans hpM
    calc
      c * _ ≤ c * M := mul_le_mul_of_nonneg_left (hu.trans hsize) hc
      _ = α * b / 2 := hcM
      _ ≤ α * r.card := by linarith only [mul_le_mul_of_nonneg_left hv ha]
      _ ≤ cut G r (p \ a) := hold'
      _ ≤ cut G a (p \ a) := by exact_mod_cast cut_mono G hra (fun ⦃_⦄ h ↦ h)
  · have hnew : b/2 * (a \ r).card ≤ cut G (a \ r) (p \ a) := by
      apply le_cut_of_le_nb
      intro x hx
      obtain ⟨hxa,hxr⟩ := Finset.mem_sdiff.mp hx
      have hxs : x ∉ s := fun h ↦ hxr (Finset.mem_inter.mpr ⟨h,hxa⟩)
      have hdegree := hn x (Finset.mem_sdiff.mpr ⟨hap hxa,hxs⟩)
      have hsplit := cut_split_right G hrs {x}
      simp only [cut_singleton] at hsplit
      have hcount : ((nb G x s).card : ℝ) = (nb G x (s \ r)).card + (nb G x r).card := by
        exact_mod_cast hsplit
      have hop : (nb G x (s \ r)).card ≤ (nb G x (p \ a)).card :=
        Finset.card_le_card (Finset.filter_subset_filter _ ht)
      linarith only [hcount, hdegree, hv, Nat.cast_le (α := ℝ) |>.mpr (card_nb_le G x r),
        Nat.cast_le (α := ℝ) |>.mpr hop]
    have hca : c ≤ α := (div_le_iff₀ (by positivity : 0 < 2*M)).mpr (by
      nlinarith only [mul_le_mul_of_nonneg_left hbM ha, mul_nonneg ha hM.le])
    have hcb : c ≤ b/2 := (div_le_iff₀ (by positivity : 0 < 2*M)).mpr (by
      linarith only [mul_le_mul_of_nonneg_right haM hb])
    have hcard : (((a \ r).card : ℝ) + r.card) = a.card := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card hra
    have hsplit : (cut G a (p \ a) : ℝ) = cut G (a \ r) (p \ a) + cut G r (p \ a) := by
      exact_mod_cast cut_split_left G hra (p \ a)
    calc
      c * _ ≤ c * a.card := mul_le_mul_of_nonneg_left hu hc
      _ = c * (a \ r).card + c * r.card := by rw [← mul_add, hcard]
      _ ≤ b/2 * (a \ r).card + α * r.card := by gcongr
      _ ≤ cut G a (p \ a) := by linarith only [hsplit, hnew, hold']

open Classical in
/-- Adding vertices with at least `b` old neighbors to an `α`-expanding set gives
expansion `α*b/(2*M)`. Here `M` need only bound the order of the enlarged set. -/
theorem expOn_layer {G : SimpleGraph V} {s p : Finset V} (hsp : s ⊆ p)
    {α b M : ℝ} (hM : 0 < M) (hpM : (p.card : ℝ) ≤ M)
    (ha : 0 ≤ α) (haM : α ≤ M) (hb : 0 ≤ b) (hbM : b ≤ M)
    (he : ExpOn G s α) (hn : ∀ x ∈ p \ s, b ≤ ((nb G x s).card : ℝ)) :
    ExpOn G p (α * b / (2*M)) := by
  classical
  intro a hap
  have hor := @layer_shore _ G s p hsp α b M hM hpM ha haM hb hbM he hn
  by_cases h : (s ∩ a).card ≤ (s \ (s ∩ a)).card
  · exact hor hap h
  · have hswap : s ∩ (p \ a) = s \ (s ∩ a) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_sdiff]
      specialize @hsp x
      tauto
    have hh := hor (a := p \ a) Finset.sdiff_subset (by
      rw [hswap, Finset.sdiff_sdiff_eq_self Finset.inter_subset_left]; omega)
    rwa [Finset.sdiff_sdiff_eq_self hap, min_comm, cut_comm] at hh

end EG184
