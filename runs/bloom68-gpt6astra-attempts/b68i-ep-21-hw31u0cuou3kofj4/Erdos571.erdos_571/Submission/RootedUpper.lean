import Submission.AnchoredUpper
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Upper bounds for every fixed positive power of a rooted word witness.
The seed is an ordinary star. The closure uses the actual proved rooted-power
containment, not a subdivision or tree-only substitute. -/
open scoped BigOperators
open SimpleGraph Finset Filter Asymptotics

namespace AnchoredUpper

/-- Upper bounds are monotone under ordinary (not induced) containment. -/
theorem upper_mono {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (h : H.IsContained G) {p : ℝ} (hG : Upper G p) : Upper H p := by
  apply Asymptotics.IsBigO.trans (g := fun n : ℕ => (extremalNumber n G : ℝ)) _ hG
  apply IsBigO.of_bound 1
  filter_upwards [] with n
  simp only [Real.norm_natCast,one_mul]
  exact_mod_cast h.extremalNumber_le (n := n)

theorem upper_iso {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (e : H ≃g G) {p : ℝ} (hG : Upper G p) : Upper H p :=
  upper_mono ⟨e.toCopy⟩ hG

/-- A sufficiently large neighborhood contains any fixed finite star. -/
theorem star_copy_of_degree {V W : Type*} [Fintype V] [Fintype W]
    (r : V) (G : SimpleGraph W) [DecidableRel G.Adj] (v : W)
    (hdeg : Fintype.card V ≤ G.degree v) : Nonempty ((starGraph r).Copy G) := by
  classical
  obtain ⟨e,he⟩ := Reservoir.exists_embedding_mem {x : V // x ≠ r} (G.neighborFinset v)
    ((Fintype.card_subtype_le _).trans (by simpa using hdeg))
  have hne (x : {x : V // x ≠ r}) : v ≠ e x :=
    ((G.mem_neighborFinset _ _).mp (he x)).ne
  let f (x : V) : W := if h : x = r then v else e ⟨x,h⟩
  have hfr : f r = v := by simp [f]
  have hfx (x : V) (hx : x ≠ r) : f x = e ⟨x,hx⟩ := by simp [f,hx]
  refine ⟨{ toHom := {toFun := f, map_rel' := ?_}, injective' := ?_ }⟩
  · intro x y h
    obtain ⟨hne',hxy⟩ := starGraph_adj.mp h
    rcases hxy with hx | hy
    · subst x
      have hy : y ≠ r := Ne.symm hne'
      rw [hfr,hfx y hy]
      exact (G.mem_neighborFinset _ _).mp (he ⟨y,hy⟩)
    · subst y
      rw [hfx x hne',hfr]
      exact ((G.mem_neighborFinset _ _).mp (he ⟨x,hne'⟩)).symm
  · intro x y h
    change f x = f y at h
    by_cases hx : x = r
    · subst x
      by_cases hy : y = r
      · exact hy.symm
      · rw [hfr,hfx y hy] at h
        exact (hne ⟨y,hy⟩ h).elim
    · by_cases hy : y = r
      · subst y
        rw [hfx x hx,hfr] at h
        exact (hne ⟨x,hx⟩ h.symm).elim
      · rw [hfx x hx,hfx y hy] at h
        exact congrArg Subtype.val (e.injective h)

/-- An elementary linear bound suffices for the seed, for every fixed power. -/
theorem star_upper {V : Type*} [Fintype V] (r : V) : Upper (starGraph r) 1 := by
  have hbound (n : ℕ) : extremalNumber n (starGraph r) ≤ Fintype.card V * n := by
    classical
    rw [← Fintype.card_fin n,extremalNumber_le_iff]
    intro G _ hfree
    have hdeg (v : Fin n) : G.degree v ≤ Fintype.card V := by
      by_contra h
      exact hfree (star_copy_of_degree r G v (by omega))
    have hsum : ∑ v : Fin n, G.degree v ≤ ∑ _v : Fin n, Fintype.card V :=
      sum_le_sum (fun v _ => hdeg v)
    rw [G.sum_degrees_eq_twice_card_edges] at hsum
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hsum
    simp only [Fintype.card_fin]
    nlinarith
  apply IsBigO.of_bound (Fintype.card V)
  filter_upwards [] with n
  simpa only [Real.rpow_one,Real.norm_natCast] using
    (show (extremalNumber n (starGraph r) : ℝ) ≤ (Fintype.card V : ℝ) * n by exact_mod_cast hbound n)

end AnchoredUpper

namespace RootedGraph
open AnchoredUpper

namespace Frame
variable {V E : Type*} (F : Frame V E)

/-- The relation presentation is isomorphic to the frame's ordinary graph. -/
def relationIso : AnchoredUpper.base F.relation ≃g F.graph where
  toEquiv := F.splitEquiv.symm
  map_rel_iff' := by
    rintro (u|w) (u'|w')
    · change F.graph.Adj u.val u'.val ↔ False
      constructor
      · intro h
        have hh := F.coloring.valid h
        change F.color u.val ≠ F.color u'.val at hh
        exact hh (u.property.trans u'.property.symm)
      · exact False.elim
    · rfl
    · exact F.graph.adj_comm _ _
    · change F.graph.Adj w.val w'.val ↔ False
      constructor
      · intro h
        have hh := F.coloring.valid h
        change F.color w.val ≠ F.color w'.val at hh
        exact hh (w.property.trans w'.property.symm)
      · exact False.elim

end Frame

namespace Witness

/-- Each positive power is allowed its own extremal constant. -/
def PowerUpper (F : Witness) : Prop :=
  ∀ t : ℕ, 0 < t → Upper (F.frame.power F.valid.independent t).graph (1+(F.exponent : ℝ))

theorem edge_power_upper : edge.PowerUpper := by
  intro t _
  have he : edge.exponent = 0 := by simp [exponent]
  rw [he]
  norm_num
  change Upper (seed.power seed_valid.independent t).graph 1
  rw [seed_power_star]
  exact star_upper _

theorem Ak_exponent_real (F : Witness) (k : ℕ) (hk : 0 < k) :
    ((F.Ak k hk).exponent : ℝ) = 1 / ((k : ℝ)+1-(F.exponent : ℝ)) := by
  change ((1-((F.frame.Ak k).a : ℚ)/(F.frame.Ak k).b : ℚ) : ℝ) = _
  rw [F.frame.Ak_exponent F.valid hk]
  simp only [RationalGeneration.step,exponent,a,b,Rat.cast_div,Rat.cast_one,Rat.cast_sub,Rat.cast_add,Rat.cast_natCast]

/-- Rooted closure of the upper invariant. -/
theorem Ak_power_upper_of_conversion (hreg : UpperConversion.{0})
    (F : Witness) (hF : F.PowerUpper) (hβ0 : 0 ≤ F.exponent) (hβ1 : F.exponent < 1)
    (k : ℕ) (hk : 0 < k) : (F.Ak k hk).PowerUpper := by
  classical
  intro t ht
  let P := F.frame.power F.valid.independent t
  have hc : (base P.relation).Connected := P.relationIso.connected_iff.mpr
    (F.frame.power_connected F.valid.independent F.valid.connected F.valid.root_nonempty ht)
  have hu : Upper (base P.relation) (1+(F.exponent : ℝ)) := upper_iso P.relationIso (hF t ht)
  have hord := ordinary_upper_of_conversion hreg P.relation hc k hk (F.exponent : ℝ)
    (by exact_mod_cast hβ0) (by exact_mod_cast hβ1) hu
  rw [Ak_exponent_real]
  exact upper_mono (F.frame.power_contained F.valid.independent k t) hord

/-- Every admissible word has the upper invariant, including every fixed
positive rooted power. -/
theorem ofWord_power_upper_of_conversion (hreg : UpperConversion.{0})
    {ks : List ℕ} (hks : RationalGeneration.Admissible ks) : (ofWord ks).PowerUpper := by
  induction ks using List.reverseRecOn with
  | nil => exact edge_power_upper
  | append_singleton ks k ih =>
    obtain ⟨hks,hk⟩ := (by simpa using hks : RationalGeneration.Admissible ks ∧ 1 ≤ k)
    rw [ofWord_append ks k hk]
    have hβ := RationalGeneration.eval_mem_Ico hks
    rw [← ofWord_exponent hks] at hβ
    exact Ak_power_upper_of_conversion hreg (ofWord ks) (ih hks) hβ.1 hβ.2 k hk

/-- An actual balanced witness at each rational exponent, with all its fixed
positive powers satisfying the upper bound and with exact canonical counts. -/
theorem exists_rational_upper_of_conversion (hreg : UpperConversion.{0})
    (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ F : Witness, F.exponent = β ∧ F.a = β.den-β.num.toNat ∧ F.b = β.den ∧ F.PowerUpper := by
  obtain ⟨ks,hks,heval,hc⟩ := RationalGeneration.exists_word_counts β hβ0 hβ1
  have hcount := (ofWord_counts hks).trans hc
  exact ⟨ofWord ks,(ofWord_exponent hks).trans heval,congrArg Prod.fst hcount,
    congrArg Prod.snd hcount,ofWord_power_upper_of_conversion hreg hks⟩

/-- Unconditional upper closure under a positive anchored operation. -/
theorem Ak_power_upper (F : Witness) (hF : F.PowerUpper)
    (hβ0 : 0 ≤ F.exponent) (hβ1 : F.exponent < 1) (k : ℕ) (hk : 0 < k) :
    (F.Ak k hk).PowerUpper :=
  Ak_power_upper_of_conversion UpperRegularization.conversion F hF hβ0 hβ1 k hk

/-- **Rooted-word upper theorem:** every fixed positive power of every
admissible word witness has the upper bound at its balanced density exponent. -/
theorem ofWord_power_upper {ks : List ℕ} (hks : RationalGeneration.Admissible ks) :
    (ofWord ks).PowerUpper :=
  ofWord_power_upper_of_conversion UpperRegularization.conversion hks

/-- Public word entrypoint with the exponent and quantifier over powers
expanded. The constant may depend on the word and on the fixed power `t`. -/
theorem ofWord_upper {ks : List ℕ} (hks : RationalGeneration.Admissible ks)
    (t : ℕ) (ht : 0 < t) :
    IsBigO atTop
      (fun n : ℕ => (extremalNumber n
        ((ofWord ks).frame.power (ofWord ks).valid.independent t).graph : ℝ))
      (fun n : ℕ => (n : ℝ)^(1+(RationalGeneration.eval ks : ℝ))) := by
  have h := ofWord_power_upper hks t ht
  rwa [ofWord_exponent hks] at h

/-- Every rational in `[0,1)` has an actual finite, connected, balanced
rooted witness with the exact canonical counts and all fixed-power uppers. -/
theorem exists_rational_upper (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    ∃ F : Witness, F.exponent = β ∧ F.a = β.den-β.num.toNat ∧ F.b = β.den ∧ F.PowerUpper :=
  exists_rational_upper_of_conversion UpperRegularization.conversion β hβ0 hβ1

/-- The canonical terminating rational word realizes the upper bound. -/
theorem rational_word_upper (β : ℚ) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (t : ℕ) (ht : 0 < t) :
    Upper ((ofWord (RationalGeneration.word β)).frame.power
      (ofWord (RationalGeneration.word β)).valid.independent t).graph (1+(β : ℝ)) := by
  obtain ⟨hks,heval,_⟩ := RationalGeneration.word_spec β hβ0 hβ1
  have h := ofWord_upper hks t ht
  rwa [heval] at h

/-- Upper-bound entrypoint for every rational `α ∈ [1,2)`. The witness bundle
includes the proved finite graph, connected bipartition, root validity and
incident-edge balance. This does not assert or assume the lower bound. -/
theorem exists_balanced_witness_upper (α : ℚ) (hα1 : 1 ≤ α) (hα2 : α < 2) :
    ∃ F : Witness, ∀ t : ℕ, 0 < t →
      IsBigO atTop
        (fun n : ℕ => (extremalNumber n (F.frame.power F.valid.independent t).graph : ℝ))
        (fun n : ℕ => (n : ℝ)^(α : ℝ)) := by
  obtain ⟨F,he,_,_,hF⟩ := exists_rational_upper (α-1) (by linarith) (by linarith)
  refine ⟨F,?_⟩
  intro t ht
  have h := hF t ht
  rw [he] at h
  have hα : 1+((α-1 : ℚ) : ℝ) = (α : ℝ) := by push_cast; ring
  rwa [hα] at h

end Witness
end RootedGraph
