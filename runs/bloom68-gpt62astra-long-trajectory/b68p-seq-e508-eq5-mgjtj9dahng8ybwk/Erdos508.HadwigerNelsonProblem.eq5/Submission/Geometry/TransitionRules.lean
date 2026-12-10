import Submission.Geometry.TransitionPose

/-! # Realization of the semantic wheel rules

The fixed types are the actual closure lists at the six limiting feet and the
hub. A table is read at a single fresh unit turn, and only the fresh entries
are tested for transverse disjointness.
-/

namespace Erdos508.Geometry
open Set Filter Topology Flower

variable {C : Cover} {x : ℂ}

private theorem disjoint_of_bar (hs : C.Shadows) {z p v y : ℂ} (hr : C.RegularAt z p)
    (hn : ‖v‖ = 1) (ht : (star p*v).im ≠ 0) (he : z+p+v = y) :
    Disjoint (C.L (z+p)) (C.L y) := by
  rw [← he]
  exact Finset.disjoint_left.mpr fun i hi => hs z p v i (hr.arc hi) hn ht

/-- The unit chord to the next slot is transverse to the regular source. -/
theorem Cover.word_adjacent (hs : C.Shadows) {u : Circle} (hu : C.good x u) (k : Fin 6) :
    Disjoint (C.word x u k) (C.word x u (k+1)) := by
  apply disjoint_of_bar hs (p := (dir u k : ℂ)) (hu k) (Circle.norm_coe (dir u (k+2))) _
    (foot_next x u k)
  rw [dir_add, Circle.coe_mul, ← mul_assoc, star_coe_mul_self, one_mul]
  exact omega_im

/-- A sixth-turn shifts the word and preserves its regularity. -/
theorem Cover.occurs_shift {W : Tables.Word} (hw : C.Occurs x W) :
    C.Occurs x (fun k => W (k+1)) := by
  obtain ⟨u, hu, rfl⟩ := hw
  have eqdir (k : Fin 6) : dir (u*sixth) k = dir u (k+1) := by
    simp only [dir, hex_add, hex_one]; ac_rfl
  refine ⟨u*sixth, fun k => ?_, funext fun k => ?_⟩
  · change C.RegularAt x (dir (u*sixth) k : ℂ)
    rw [eqdir]; exact hu (k+1)
  · change C.L (x + (dir (u*sixth) k : ℂ)) = C.L (x + (dir u (k+1) : ℂ))
    rw [eqdir]

namespace Transition

private theorem cone_at (hop : C.Opposite) {t : Circle} (hr : C.good x t) (k : Fin 6) :
    Tables.Cone (C.L x) (C.word x t k) (C.word x t (k+3)) := by
  have he : (dir t (k+3) : ℂ) = -(dir t k : ℂ) := by simp only [dir, Circle.coe_mul, hex_opp, mul_neg]
  have hr' : C.RegularAt x (dir t (k+3) : ℂ) := hr (k+3)
  rw [he] at hr'
  intro hx
  change 2 ≤ (C.L x \ (C.L (x + (dir t k : ℂ)) ∪ C.L (x + (dir t (k+3) : ℂ)))).card
  rw [he]
  exact hop x _ hx (Circle.norm_coe _) (hr k) hr'

private theorem pin_at (C : Cover) (x : ℂ) (v : Circle) : Tables.Pin (C.L (x+(v : ℂ))) (C.L x) := by
  by_cases h : (C.L (x+(v : ℂ))).card = 1 ∨ (C.L x).card = 1
  · exact Or.inl (C.pins _ _ (by simp [dist_eq_norm, Circle.norm_coe]) h)
  · have h₁ := Finset.card_pos.mpr (C.nonempty (x+(v : ℂ)))
    have h₂ := Finset.card_pos.mpr (C.nonempty x)
    exact Or.inr ⟨by omega, by omega⟩

/-- At a fixed column in one table the satellite bar equals the center bar.
The latter was avoided as a parallel direction when choosing this turn. -/
private theorem Prepared.same_column {p : Fin 7 → ℂ} {t : Circle} (h : Prepared C p t)
    (hs : C.Shadows) (i j : Fin 7) (k : Fin 6) (hn : ‖p j-p i‖ = 1) :
    Disjoint (C.word (p i) t k) (C.word (p j) t k) := by
  have hne : p j ≠ p i := by intro e; simp [e] at hn
  apply disjoint_of_bar hs (h.good i k) hn (h.transverse i j k hne)
  change p i + (dir t k : ℂ) + (p j-p i) = p j + (dir t k : ℂ)
  abel

/-- The two prepared poses read actual tables on the same fixed centers. -/
theorem rules_of_prepared (hsmall : C.Small) (hop : C.Opposite) (hs : C.Shadows)
    (nofive : ∀ y, (C.L y).card ≤ 4) (hx : (C.L x).card = 4) {s : Circle} {t : Fin 2 → Circle}
    (h : ∀ a, Prepared C (wheel x s) (t a)) :
    Tables.Rules (C.L x) (C.word x (t 0)) (C.word x (t 1)) (fun i => C.L (wheel x s i))
      (fun a i => C.word (wheel x s i) (t a)) where
  four := hx
  center := rfl
  fixedSize i := ⟨Finset.card_pos.mpr (C.nonempty _), nofive _⟩
  last₀ := rfl
  last₁ := rfl
  small a i k := ⟨Finset.card_pos.mpr (C.nonempty _),
    hsmall _ _ (Circle.coe_ne_zero (dir (t a) k)) ((h a).good i k)⟩
  pin a i k := pin_at C _ (dir (t a) k)
  row a i k := Cover.word_adjacent hs ((h a).good i) k
  rim a i k := by
    apply (h a).same_column hs
    simp only [wheel_rim, ← foot_next x s i, add_sub_cancel_left, Circle.norm_coe]
  spoke a i k := by
    apply (h a).same_column hs
    simp [foot, Circle.norm_coe]
  cone a i k := cone_at hop ((h a).good i) k
  arrive a r := ⟨((h a).arrive r).1, fun b l => ((h a).arrive r).2 (dir (t b) l) ((h b).good _ l)⟩

end Transition

/-- Any two word domains clustering at the same direction admit the concrete
rules. The existential witnesses are just two turns; no lists are guessed. -/
theorem Cover.rules_of_cluster (hsmall : C.Small) (hop : C.Opposite) (hs : C.Shadows)
    (nofive : ∀ y, (C.L y).card ≤ 4) (hr : C.ReturnFilter) (hx : (C.L x).card = 4)
    {s : Circle} {W D : Tables.Word} (hw : s ∈ closure (C.poseDomain x W))
    (hd : s ∈ closure (C.poseDomain x D)) :
    ∃ t : Fin 2 → Circle, Tables.Rules (C.L x) W D (fun i => C.L (Transition.wheel x s i))
      (fun a i => C.word (Transition.wheel x s i) (t a)) := by
  obtain ⟨u, hu, h₀⟩ := (Transition.frequently_prepared C hr hw).exists
  obtain ⟨v, hv, h₁⟩ := (Transition.frequently_prepared C hr hd).exists
  let t : Fin 2 → Circle := ![u,v]
  have prep (a : Fin 2) : Transition.Prepared C (Transition.wheel x s) (t a) := by
    fin_cases a
    · exact h₀
    · exact h₁
  refine ⟨t, ?_⟩
  rw [← hu.2, ← hv.2]
  exact Transition.rules_of_prepared hsmall hop hs nofive hx prep

end Erdos508.Geometry
