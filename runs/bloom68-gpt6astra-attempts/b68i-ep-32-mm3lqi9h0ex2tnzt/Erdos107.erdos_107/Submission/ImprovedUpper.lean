import Submission.Normalization
/-! The projective improvement of the classical binomial polygon bound. -/
open EuclideanGeometry
namespace Erdos107.Upper

lemma cup_insert_left {α : Type*} [DecidableEq α] (p : α → ℝ²)
    {s : Finset α} {o : α} (hs : Lower.Cup p s)
    (hleft : ∀ x ∈ s, p o 0 < p x 0)
    (hdir : ∀ x ∈ s, ∀ y ∈ s, p x 0 < p y 0 → 0 < orient (p o) (p x) (p y)) :
    Lower.Cup p (insert o s) := by
  intro a ha b hb c hc hab hbc
  by_cases ha0 : a = o
  · subst a
    by_cases hb0 : b = o
    · subst b
      exact False.elim (lt_irrefl _ hab)
    · have hb' : b ∈ s := (Finset.mem_insert.mp hb).resolve_left hb0
      by_cases hc0 : c = o
      · subst c
        exact False.elim (lt_asymm (hleft b hb') hbc)
      · exact hdir b hb' c ((Finset.mem_insert.mp hc).resolve_left hc0) hbc
  · have ha' : a ∈ s := (Finset.mem_insert.mp ha).resolve_left ha0
    by_cases hb0 : b = o
    · subst b
      exact False.elim (lt_asymm (hleft a ha') hab)
    · have hb' : b ∈ s := (Finset.mem_insert.mp hb).resolve_left hb0
      by_cases hc0 : c = o
      · subst c
        exact False.elim (lt_asymm (hleft b hb') hbc)
      · exact hs a ha' b hb' c ((Finset.mem_insert.mp hc).resolve_left hc0) hab hbc

end Erdos107.Upper
namespace Erdos107

/-- A projectively normalized vertex extends every cup in the remaining points.
Combining this with cups--caps improves the classical binomial upper bound.
The estimate is still weaker than the sharp exponential conjecture. -/
theorem improved_upper_add_three (k : ℕ) (s : Finset ℝ²)
    (hcard : (2 * k + 1).choose k + 2 ≤ s.card)
    (hgen : NonTrilinear (s : Set ℝ²)) : HasConvexNGon (k + 3) (s : Set ℝ²) := by
  classical
  have hs : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨o,ho,F,hFi,hFg,hleft,hdir,hback⟩ := Projective.normalize_finset s hs hgen
  let p : s → ℝ² := fun i => i.1
  let q : s → ℝ² := fun i => F (p i)
  let a₀ : s := ⟨o,ho⟩
  have hpx : Function.Injective p := Subtype.val_injective
  have hqi : Function.Injective (fun i => q i 0) := by
    intro a b he
    exact Subtype.ext (hFi a.2 b.2 he)
  have hqne (a b : s) (hab : q a 0 < q b 0) : q a ≠ q b := by
    intro he
    exact hab.ne (congrArg (fun x : ℝ² => x 0) he)
  have hqr : Lower.Regular q := by
    refine ⟨hqi, ?_⟩
    intro a b c hab hbc hzero
    apply hFg ⟨p a,a.2,rfl⟩ ⟨p b,b.2,rfl⟩ ⟨p c,c.2,rfl⟩
      (hqne a b hab) (hqne b c hbc) (hqne a c (hab.trans hbc))
    exact Upper.collinear_of_orient_eq_zero hzero
  let u : Finset s := Finset.univ.erase a₀
  have hucard : u.card = s.card - 1 := by
    simp [u, Finset.card_erase_of_mem]
  have hc : (k + (k + 1)).choose k + 1 ≤ u.card := by
    have he : k + (k + 1) = 2 * k + 1 := by omega
    rw [he,hucard]
    omega
  have hne (a : s) (ha : a ∈ u) : p a ≠ o := by
    intro he
    have haa : a = a₀ := Subtype.ext he
    exact (Finset.mem_erase.mp ha).1 haa
  have hex : ∃ t : Finset s, t.card = k + 3 ∧ ConvexIndep (q '' (t : Set s)) := by
    rcases Upper.cups_caps k (k + 1) hqr u hc with
      ⟨t,htu,htc,htcup⟩ | ⟨t,htu,htc,htcap⟩
    · have ha₀ : a₀ ∉ t := by
        intro ha
        exact (Finset.mem_erase.mp (htu ha)).1 rfl
      refine ⟨insert a₀ t, ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem ha₀, htc]
      · apply Upper.cup_convexIndep hqr
        apply Upper.cup_insert_left q htcup
        · intro a ha
          exact hleft (p a) a.2 (hne a (htu ha))
        · intro a ha b hb hab
          exact hdir (p a) a.2 (p b) b.2 (hne a (htu ha)) (hne b (htu hb)) hab
    · refine ⟨t, by omega, Upper.cap_convexIndep hqr htcap⟩
  obtain ⟨t,htc,htconv⟩ := hex
  refine ⟨t.image p, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hpx, htc]
  · rintro _ hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact a.2
  · rw [Finset.coe_image]
    apply hback
    · rintro _ ⟨a,_,rfl⟩
      exact a.2
    · simpa only [Set.image_image, Function.comp_def, q] using htconv

/-- The refined universal upper bound obtained from projective normalization.
This does not assert equality with the exponential lower bound. -/
theorem improved_explicit_upper (n : ℕ) (hn : 3 ≤ n) (s : Finset ℝ²)
    (hcard : (2 * n - 5).choose (n - 3) + 2 ≤ s.card)
    (hgen : NonTrilinear (s : Set ℝ²)) : HasConvexNGon n (s : Set ℝ²) := by
  have he : n - 3 + 3 = n := by omega
  have he' : 2 * (n - 3) + 1 = 2 * n - 5 := by omega
  simpa only [he] using improved_upper_add_three (n - 3) s (by rwa [he']) hgen

end Erdos107
