import FormalConjecturesUtil

/-! Deterministic composition of a translated-key primary bit and two sparse
correction bits. The only input about degeneracy is a bound on its number of
labels and constancy of the first correction on each such fiber. -/

namespace Erdos138.LF

open Finset

/-- Number of occurrences of bit `b` on the selected indices. -/
def wordMass {ι : Type*} (A : Finset ι) (w : ι → Bool) (b : Bool) : ℕ :=
  (A.filter (fun i => w i = b)).card

/-- Indices bearing a particular label. -/
def wordFiber {ι Z : Type*} [DecidableEq Z] (A : Finset ι) (ℓ : ι → Z) (z : Z) : Finset ι :=
  A.filter (fun i => ℓ i = z)

/-- Mass of a collection of labels. -/
def keyMass {ι Z : Type*} [DecidableEq Z] (A : Finset ι) (ℓ : ι → Z) (H : Finset Z) : ℕ :=
  (A.filter (fun i => ℓ i ∈ H)).card

lemma sum_wordFiber_eq_keyMass {ι Z : Type*} [DecidableEq Z] (A : Finset ι) (ℓ : ι → Z)
    (H : Finset Z) : (∑ z ∈ H, (wordFiber A ℓ z).card) = keyMass A ℓ H := by
  exact Finset.sum_card_fiberwise_eq_card_filter A H ℓ

lemma sum_wordFiber_bit_le {ι Z : Type*} [DecidableEq Z] (A : Finset ι) (ℓ : ι → Z)
    (H : Finset Z) (w : ι → Bool) (b : Bool) :
    ∑ z ∈ H, wordMass (wordFiber A ℓ z) w b ≤ wordMass A w b := by
  calc
    _ = ∑ z ∈ H, (wordFiber (A.filter (fun i => w i = b)) ℓ z).card := by
      apply sum_congr rfl; intro z _; simp [wordMass, wordFiber, filter_filter, and_comm]
    _ = _ := sum_wordFiber_eq_keyMass _ _ _
    _ ≤ _ := Finset.card_le_card <| Finset.filter_subset _ _

/-- Removing the flip sites from the old witnesses leaves new witnesses. -/
lemma wordMass_le_xor_add {ι : Type*} (A : Finset ι) (w f : ι → Bool) (b : Bool) :
    wordMass A w b ≤ wordMass A (fun i => w i ^^ f i) b + wordMass A f true := by
  classical
  apply (card_le_card (t := (A.filter (fun i => (w i ^^ f i) = b)) ∪ A.filter (fun i => f i = true)) ?_).trans (card_union_le _ _)
  intro i hi
  rcases mem_filter.mp hi with ⟨hm, hw⟩
  cases hf : f i with
  | false => exact mem_union_left _ <| mem_filter.mpr ⟨hm, by simpa [hf] using hw⟩
  | true => exact mem_union_right _ <| mem_filter.mpr ⟨hm, hf⟩

lemma wordMass_le_regular_add_keyMass {ι Z : Type*} [DecidableEq Z] (A : Finset ι)
    (ℓ : ι → Z) (D : Finset Z) (w : ι → Bool) (b : Bool) :
    wordMass A w b ≤ wordMass (A.filter (fun i => ℓ i ∉ D)) w b + keyMass A ℓ D := by
  classical
  apply (card_le_card (t := (A.filter (fun i => ℓ i ∉ D)).filter (fun i => w i = b) ∪
    A.filter (fun i => ℓ i ∈ D)) ?_).trans (card_union_le _ _)
  intro i hi
  rcases mem_filter.mp hi with ⟨hm, hw⟩
  by_cases hD : ℓ i ∈ D
  · exact mem_union_right _ <| mem_filter.mpr ⟨hm, hD⟩
  · exact mem_union_left _ <| mem_filter.mpr ⟨mem_filter.mpr ⟨hm, hD⟩, hw⟩

/-- Concentration on a few labels, after discarding the exceptional and light
ones. The `9/10`, `1/10`, `1/8` constants leave a margin greater than `1/2`. -/
lemma keyMass_good_heavy {ι Z : Type*} [DecidableEq Z] (A : Finset ι)
    (ℓ : ι → Z) (H D : Finset Z) (s : ℕ) (hs : H.card ≤ s)
    (hm : 9 * (A.card : ℝ) ≤ 10 * (keyMass A ℓ H : ℝ))
    (hd : 8 * (keyMass A ℓ D : ℝ) ≤ A.card) :
    ∃ M : Finset Z, (∀ z ∈ M, z ∉ D ∧ A.card ≤ 10 * s * (wordFiber A ℓ z).card) ∧
      (A.card : ℝ) ≤ 2 * (keyMass A ℓ M : ℝ) := by
  classical
  let light : Finset Z := H.filter (fun z => 10 * s * (wordFiber A ℓ z).card < A.card)
  let M : Finset Z := (H \ light) \ D
  have hM (z) (hz : z ∈ M) : z ∉ D ∧ A.card ≤ 10 * s * (wordFiber A ℓ z).card := by
    rcases mem_sdiff.mp hz with ⟨h1,h2⟩
    rcases mem_sdiff.mp h1 with ⟨h3,h4⟩
    exact ⟨h2, le_of_not_gt <| fun h => h4 <| mem_filter.mpr ⟨h3,h⟩⟩
  refine ⟨M, hM, ?_⟩
  have hlight : 10 * keyMass A ℓ light ≤ A.card := by
    by_cases hs0 : s = 0
    · have : H = ∅ := card_eq_zero.mp <| by omega
      simp [light, this, keyMass]
    · apply Nat.le_of_mul_le_mul_left (c := s) _ (by omega)
      calc
        s * (10 * keyMass A ℓ light) = (10*s) * (∑ z ∈ light, (wordFiber A ℓ z).card) := by
          rw [sum_wordFiber_eq_keyMass]; ring
        _ = ∑ z ∈ light, (10*s) * (wordFiber A ℓ z).card := mul_sum ..
        _ ≤ ∑ _z ∈ light, A.card := by
          gcongr with z hz; exact le_of_lt (mem_filter.mp hz).2
        _ = light.card * A.card := by simp
        _ ≤ s * A.card := Nat.mul_le_mul_right _ ((card_le_card (filter_subset ..)).trans hs)
  have hh : keyMass A ℓ H ≤ keyMass A ℓ M + keyMass A ℓ light + keyMass A ℓ D := by
    apply (card_le_card (t := ((A.filter (fun i => ℓ i ∈ M)) ∪ A.filter (fun i => ℓ i ∈ light)) ∪
      A.filter (fun i => ℓ i ∈ D)) ?_).trans
    · exact (card_union_le _ _).trans <| Nat.add_le_add_right (card_union_le _ _) _
    · intro i hi
      rcases mem_filter.mp hi with ⟨hm,hℓ⟩
      by_cases hd : ℓ i ∈ D
      · exact mem_union_right _ <| mem_filter.mpr ⟨hm,hd⟩
      · by_cases hl : ℓ i ∈ light
        · exact mem_union_left _ <| mem_union_right _ <| mem_filter.mpr ⟨hm,hl⟩
        · exact mem_union_left _ <| mem_union_left _ <| mem_filter.mpr
            ⟨hm, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hℓ,hl⟩,hd⟩⟩
  have hhr : (keyMass A ℓ H : ℝ) ≤ (keyMass A ℓ M : ℝ) + (keyMass A ℓ light : ℝ) + keyMass A ℓ D := by exact_mod_cast hh
  have hlight' : 10 * (keyMass A ℓ light : ℝ) ≤ A.card := by exact_mod_cast hlight
  linarith only [hm, hd, hhr, hlight']

/-- A positive amount of mass on at most `J` exceptional labels is witnessed
by one large exceptional fiber. -/
lemma exists_heavy_exceptional {ι Z : Type*} [DecidableEq Z] (A : Finset ι)
    (ℓ : ι → Z) (D : Finset Z) (J : ℕ) (hJ : D.card ≤ J) {σ : ℝ} (hσ : 0 < σ)
    (hA : 0 < A.card) (hd : σ * A.card ≤ 8 * (keyMass A ℓ D : ℝ)) :
    ∃ z ∈ D, σ * A.card ≤ 8 * J * ((wordFiber A ℓ z).card : ℝ) := by
  classical
  have hD : D.Nonempty := by
    by_contra! h
    have hh : keyMass A ℓ D = 0 := by simp [h, keyMass]
    rw [hh, Nat.cast_zero, mul_zero] at hd
    have : 0 < σ * (A.card : ℝ) := mul_pos hσ (by exact_mod_cast hA)
    linarith
  obtain ⟨z,hz,hmax⟩ := D.exists_max_image (fun z => (wordFiber A ℓ z).card) hD
  have : keyMass A ℓ D ≤ J * (wordFiber A ℓ z).card := by
    rw [← sum_wordFiber_eq_keyMass]
    calc
      _ ≤ ∑ _y ∈ D, (wordFiber A ℓ z).card := sum_le_sum hmax
      _ = _ := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hJ
  have hr : (keyMass A ℓ D : ℝ) ≤ (J : ℝ) * ((wordFiber A ℓ z).card : ℝ) := by exact_mod_cast this
  exact ⟨z,hz, by linarith⟩

/-- Two sparse corrections suffice once primary key fibers have parallel
curvature and the probabilistic marginal bounds are available. No independence
between the three masks is assumed in this deterministic statement. -/
theorem compose_split {ι Z : Type*} [DecidableEq Z] (A : Finset ι)
    (ℓ : ι → Z) (p : Z → Bool) (F G : ι → Bool) (D : Finset Z)
    (s J : ℕ) (σ τ : ℝ) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hτ : 0 < τ) (hτ1 : τ ≤ 1)
    (hA : 0 < A.card) (hD : D.card ≤ J)
    (hprim : (∀ b : Bool, σ * A.card ≤ (wordMass A (fun i => p (ℓ i)) b : ℝ)) ∨
      (∃ H : Finset Z, H.card ≤ s ∧ 9 * (A.card : ℝ) ≤ 10 * (keyMass A ℓ H : ℝ)))
    (hstat : ∀ z ∈ D, ∃ b : Bool, ∀ i ∈ wordFiber A ℓ z, F i = b)
    (hFcap : 8 * (wordMass (A.filter (fun i => ℓ i ∉ D)) F true : ℝ) ≤ σ * A.card)
    (hFheavy : ∀ z ∉ D, A.card ≤ 10 * s * (wordFiber A ℓ z).card →
      ∀ b : Bool, τ * ((wordFiber A ℓ z).card : ℝ) ≤ (wordMass (wordFiber A ℓ z) F b : ℝ))
    (hGcap : 8 * (wordMass A G true : ℝ) ≤ τ * (σ * A.card))
    (hGheavy : ∀ z ∈ D, σ * A.card ≤ 8 * J * ((wordFiber A ℓ z).card : ℝ) →
      ∀ b : Bool, ∃ i ∈ wordFiber A ℓ z, G i = b) :
    ∀ b : Bool, ∃ i ∈ A, ((p (ℓ i) ^^ F i) ^^ G i) = b := by
  classical
  let W := fun i => p (ℓ i) ^^ F i
  have hAr : 0 < (A.card : ℝ) := by exact_mod_cast hA
  by_cases hd : σ * A.card ≤ 8 * (keyMass A ℓ D : ℝ)
  · obtain ⟨z,hz,hm⟩ := exists_heavy_exceptional A ℓ D J hD hσ hA hd
    obtain ⟨c,hc⟩ := hstat z hz
    intro b
    obtain ⟨i,hi,hG⟩ := hGheavy z hz hm ((p z ^^ c) ^^ b)
    rcases mem_filter.mp hi with ⟨hm,hℓ⟩
    refine ⟨i,hm,?_⟩
    rw [hℓ, hc i hi, hG]
    cases (p z ^^ c) <;> cases b <;> rfl
  · intro b
    have hδ : τ * (σ * A.card) ≤ σ * A.card := mul_le_of_le_one_left (by positivity) hτ1
    have hcard : (wordMass A G true : ℝ) < (wordMass A W b : ℝ) := by
      rcases hprim with hp | ⟨H,hH,hM⟩
      · specialize hp b
        have h1 := wordMass_le_xor_add A (fun i => p (ℓ i)) F b
        have h2 := wordMass_le_regular_add_keyMass A ℓ D F true
        have h1' : (wordMass A (fun i => p (ℓ i)) b : ℝ) ≤ (wordMass A W b : ℝ) + wordMass A F true := by exact_mod_cast h1
        have h2' : (wordMass A F true : ℝ) ≤ (wordMass (A.filter (fun i => ℓ i ∉ D)) F true : ℝ) + keyMass A ℓ D := by exact_mod_cast h2
        have := mul_pos hσ hAr
        linarith
      · have hsA : σ * A.card ≤ A.card := mul_le_of_le_one_left (by positivity) hσ1
        obtain ⟨M,hmem,hMass⟩ := keyMass_good_heavy A ℓ H D s hH hM (by linarith)
        have hf (z) (hz : z ∈ M) : τ * ((wordFiber A ℓ z).card : ℝ) ≤ (wordMass (wordFiber A ℓ z) W b : ℝ) := by
          rcases hmem z hz with ⟨hn,hl⟩
          have h := hFheavy z hn hl (p z ^^ b)
          suffices eh : wordMass (wordFiber A ℓ z) W b = wordMass (wordFiber A ℓ z) F (p z ^^ b) by rwa [eh]
          unfold wordMass; congr 1
          ext i
          simp only [wordFiber, mem_filter]
          by_cases he : ℓ i = z
          · simp [W,he]; cases p z <;> cases F i <;> cases b <;> simp
          · simp [he]
        have hsum := sum_le_sum hf
        rw [← mul_sum] at hsum
        norm_cast at hsum
        have hm : τ * (keyMass A ℓ M : ℝ) ≤ (wordMass A W b : ℝ) := by
          rw [← sum_wordFiber_eq_keyMass]
          have hu : (↑(∑ z ∈ M, wordMass (wordFiber A ℓ z) W b) : ℝ) ≤ (wordMass A W b : ℝ) := by exact_mod_cast sum_wordFiber_bit_le A ℓ M W b
          exact hsum.trans hu
        have := mul_le_mul_of_nonneg_left hsA hτ.le
        have := mul_le_mul_of_nonneg_left hMass hτ.le
        have := mul_pos hτ hAr
        linarith
    have hnat : wordMass A G true < wordMass A W b := by exact_mod_cast hcard
    have hpos : 0 < wordMass A (fun i => W i ^^ G i) b := by have := wordMass_le_xor_add A W G b; omega
    rcases card_pos.mp hpos with ⟨i,hi⟩
    exact ⟨i, (mem_filter.mp hi).1, (mem_filter.mp hi).2⟩

#print axioms compose_split

end Erdos138.LF
