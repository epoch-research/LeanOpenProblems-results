import Submission.Proof.Work8.Packing

/-! # Recovering ordinary lines from sparse modular word agreement

A point `d ↦ (d,y d)` fits the symbol `t p` if it lies on the line of intercept `A`
and slope `t p` modulo `p`. Three fitting points have a determinant divisible by `p`;
this gives the pairwise overlap bound for the secant list of a word. No bound on the
CRT origin `A` or the symbols `t p` is needed, and no modular inverse is taken.
-/

namespace Sec8

/-- Agreement with the modular line at a single coordinate. -/
def ModFit (A : ℤ) (y t : ℕ → ℤ) (d p : ℕ) : Prop := (p : ℤ) ∣ y d - A - t p * d

/-- Signed area determinant. -/
def area (y : ℕ → ℤ) (a b c : ℕ) : ℤ :=
  (y c - y a) * ((b : ℤ) - a) - (y b - y a) * ((c : ℤ) - a)

/-- All three symbol matches force the modulus to divide this area; the result also
works for composite moduli, including when some abscissas coincide modulo `p`. -/
theorem dvd_area_of_fit {A : ℤ} {y t : ℕ → ℤ} {p a b c : ℕ}
    (ha : ModFit A y t a p) (hb : ModFit A y t b p) (hc : ModFit A y t c p) :
    (p : ℤ) ∣ area y a b c := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨v, hv⟩ := hb
  obtain ⟨w, hw⟩ := hc
  refine ⟨(w - u) * ((b : ℤ) - a) - (v - u) * ((c : ℤ) - a), ?_⟩
  unfold area
  linear_combination ((b : ℤ) - a) * (hw - hu) - ((c : ℤ) - a) * (hv - hu)

/-- Height of the area determinant of three points in the square `[0,X]²`. -/
theorem area_natAbs_le (y : ℕ → ℤ) {a b c X : ℕ}
    (ha : a ≤ X) (hb : b ≤ X) (hc : c ≤ X)
    (hya : 0 ≤ y a ∧ y a ≤ (X : ℤ)) (hyb : 0 ≤ y b ∧ y b ≤ (X : ℤ))
    (hyc : 0 ≤ y c ∧ y c ≤ (X : ℤ)) : (area y a b c).natAbs ≤ 2 * X ^ 2 := by
  have bound {z v : ℤ} (hz : 0 ≤ z ∧ z ≤ (X : ℤ)) (hv : 0 ≤ v ∧ v ≤ (X : ℤ)) :
      (z - v).natAbs ≤ X := by omega
  have hab : ((b : ℤ) - a).natAbs ≤ X := bound (by omega) (by omega)
  have hac : ((c : ℤ) - a).natAbs ≤ X := bound (by omega) (by omega)
  calc
    _ ≤ ((y c - y a) * ((b : ℤ) - a)).natAbs + ((y b - y a) * ((c : ℤ) - a)).natAbs :=
      Int.natAbs_sub_le _ _
    _ = _ := by simp only [Int.natAbs_mul]
    _ ≤ X*X + X*X := Nat.add_le_add (Nat.mul_le_mul (bound hyc hya) hab)
      (Nat.mul_le_mul (bound hyb hya) hac)
    _ = _ := by ring

/-- A total definition of the ordinary secant, used only on distinct abscissas. -/
def secant (y : ℕ → ℤ) (a b : ℕ) : Line :=
  let β := ((y b : ℚ) - y a) / ((b : ℚ) - a)
  ((y a : ℚ) - β*a, β)

/-- The ordinary line through two distinct lattice abscissas contains `c` exactly when
the integer area vanishes. -/
theorem on_secant_iff {y : ℕ → ℤ} {a b c : ℕ} (hab : a ≠ b) :
    OnLine y (secant y a b) c ↔ area y a b c = 0 := by
  have hq : (b : ℚ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.symm)
  have eq_cast : area y a b c = 0 ↔
      ((y c : ℚ) - y a) * ((b : ℚ) - a) - ((y b : ℚ) - y a) * ((c : ℚ) - a) = 0 := by
    unfold area
    norm_cast
  rw [eq_cast]
  unfold OnLine secant
  dsimp only
  constructor
  · intro h
    field_simp [hq] at h
    linarith only [h]
  · intro h
    field_simp [hq]
    linarith only [h]

/-- Any line through the given two points equals their secant. -/
theorem eq_secant {y : ℕ → ℤ} {l : Line} {a b : ℕ} (hab : a ≠ b)
    (ha : OnLine y l a) (hb : OnLine y l b) : l = secant y a b := by
  have hq : (b : ℚ) - a ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hab.symm)
  have hβ : l.2 = ((y b : ℚ) - y a) / ((b : ℚ) - a) := by
    apply (eq_div_iff hq).mpr
    rw [ha, hb]
    ring
  apply Prod.ext
  · change l.1 = (y a : ℚ) - (((y b : ℚ) - y a) / ((b : ℚ) - a))*a
    rw [← hβ, ha]; ring
  · exact hβ

/-- Two distinct secants are distinguished by a nonvanishing small determinant. Every
coordinate carrying all four matches divides it. -/
theorem separating_area {A : ℤ} {y t : ℕ → ℤ} {D : Finset ℕ} {X a b c e : ℕ}
    (hx : ∀ d ∈ D, d ≤ X) (hy : ∀ d ∈ D, 0 ≤ y d ∧ y d ≤ (X : ℤ))
    (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) (he : e ∈ D) (hab : a ≠ b) (hce : c ≠ e)
    (hne : secant y a b ≠ secant y c e) :
    ∃ z : ℤ, z ≠ 0 ∧ z.natAbs ≤ 2 * X ^ 2 ∧ ∀ p,
      ModFit A y t a p ∧ ModFit A y t b p → ModFit A y t c p ∧ ModFit A y t e p → (p : ℤ) ∣ z := by
  by_cases h : area y a b c = 0
  · have h' : area y a b e ≠ 0 := fun h' =>
      hne (eq_secant hce ((on_secant_iff hab).mpr h) ((on_secant_iff hab).mpr h'))
    exact ⟨_, h', area_natAbs_le y (hx a ha) (hx b hb) (hx e he) (hy a ha) (hy b hb) (hy e he),
      fun _ hh hhe => dvd_area_of_fit hh.1 hh.2 hhe.2⟩
  · exact ⟨_, h, area_natAbs_le y (hx a ha) (hx b hb) (hx c hc) (hy a ha) (hy b hb) (hy c hc),
      fun _ hh hhc => dvd_area_of_fit hh.1 hh.2 hhc.1⟩

/-- **Single-word sparse secant theorem.** If each point fits one word at mass `δ` and
no nonzero integer of determinant height has divisor mass above `δ⁴/8`, then apart from
at most `2/δ²` exceptions all points lie on at most `8/δ⁴` ordinary lines. The separated
packing estimates need total coordinate mass *at most* one. -/
theorem secant_lists (S D : Finset ℕ) (w : ℕ → ℝ) (y t : ℕ → ℤ) (A : ℤ) {X : ℕ} {δ : ℝ}
    (hw : ∀ p ∈ S, 0 ≤ w p) (hprob : ∑ p ∈ S, w p ≤ 1) (hd : 0 < δ)
    (hdiv : ∀ z : ℤ, z ≠ 0 → z.natAbs ≤ 2 * X ^ 2 →
      mass S w (fun p => (p : ℤ) ∣ z) ≤ (δ ^ 2 / 2) ^ 2 / 2)
    (hx : ∀ d ∈ D, d ≤ X) (hy : ∀ d ∈ D, 0 ≤ y d ∧ y d ≤ (X : ℤ))
    (hfit : ∀ d ∈ D, δ ≤ mass S w (ModFit A y t d)) :
    ∃ (U : Finset Line) (E : Finset ℕ), (U.card : ℝ) ≤ 2 / (δ ^ 2 / 2) ^ 2 ∧
      (E.card : ℝ) ≤ 2 / δ ^ 2 ∧ E ⊆ D ∧ ∀ d ∈ D, d ∈ E ∨ ∃ l ∈ U, OnLine y l d := by
  classical
  let F := ModFit A y t
  let G (k : ℕ × ℕ) (p : ℕ) : Prop := F k.1 p ∧ F k.2 p
  let τ := δ ^ 2 / 2
  let W := (D ×ˢ D).filter fun k => k.1 ≠ k.2 ∧ τ ≤ mass S w (G k)
  let line (k : ℕ × ℕ) := secant y k.1 k.2
  let U := W.image line
  have hmem {k : ℕ × ℕ} : k ∈ W ↔ (k.1 ∈ D ∧ k.2 ∈ D) ∧ k.1 ≠ k.2 ∧ τ ≤ mass S w (G k) := by
    simp only [W, Finset.mem_filter, Finset.mem_product]
  -- Fix one representative pair per distinct candidate line, without imposing an order on the pairs.
  have repr (l : U) : ∃ k ∈ W, line k = l.1 := Finset.mem_image.mp l.2
  let k (l : U) := (repr l).choose
  have hk (l : U) : k l ∈ W ∧ line (k l) = l.1 := (repr l).choose_spec
  have hin (l : U) := hmem.mp (hk l).1
  have hsep (l l' : U) (hne : l ≠ l') :
      mass S w (fun p => G (k l) p ∧ G (k l') p) ≤ τ^2 / 2 := by
    have hneq : line (k l) ≠ line (k l') := by
      rw [(hk l).2, (hk l').2]
      exact Subtype.val_injective.ne hne
    obtain ⟨z, hz, hsize, hdvd⟩ := separating_area (A := A) (t := t) hx hy
      (hin l).1.1 (hin l).1.2 (hin l').1.1 (hin l').1.2 (hin l).2.1 (hin l').2.1 hneq
    exact (mass_mono S w hw fun p _ hp => hdvd p hp.1 hp.2).trans (hdiv z hz hsize)
  have hlines := packing S w (Finset.univ : Finset U) (fun l => G (k l)) hw hprob
    (show 0 < τ by dsimp only [τ]; positivity) (le_refl (τ ^ 2 / 2))
    (fun l _ => (hin l).2.2) (fun l _ l' _ => hsep l l')
  let E := D.filter fun d => ¬∃ l ∈ U, OnLine y l d
  have hED : E ⊆ D := Finset.filter_subset _ _
  have hEsep (d : ℕ) (hdE : d ∈ E) (e : ℕ) (heE : e ∈ E) (hne : d ≠ e) :
      mass S w (fun p => F d p ∧ F e p) ≤ τ := by
    by_contra! hm
    have hW : (d,e) ∈ W := hmem.mpr ⟨⟨hED hdE, hED heE⟩, hne, hm.le⟩
    apply (Finset.mem_filter.mp hdE).2
    refine ⟨line (d,e), Finset.mem_image_of_mem line hW, (on_secant_iff hne).mpr ?_⟩
    simp [area]
  have hexcept := packing S w E F hw hprob hd (le_refl τ)
    (fun d hdE => hfit d (hED hdE)) hEsep
  refine ⟨U,E, ?_,hexcept,hED, fun d hdD => ?_⟩
  · simpa only [Finset.card_univ, Fintype.card_coe] using hlines
  · by_cases h : ∃ l ∈ U, OnLine y l d
    · exact Or.inr h
    · exact Or.inl (Finset.mem_filter.mpr ⟨hdD,h⟩)

end Sec8
