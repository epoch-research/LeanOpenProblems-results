import Submission.Geometry.FlowerBasic
import Submission.Tables.Wheel

/-! # Fresh common turns at a limiting wheel

The limiting turn only fixes the seven centers. Each fresh turn must be
regular simultaneously at all seven rows, avoid the parallel wheel bars,
and be close enough for every return. No regularity at the limiting turn
or relation between the rates of approach of two words is required.
-/

namespace Erdos508.Geometry
open Set Filter Topology

/-- The uniform return constraint, with the neighborhood chosen before either
an incoming arc or an outgoing pose is specified. -/
def Cover.ReturnFilter (C : Cover) : Prop := ∀ x : ℂ, ∀ᶠ y in 𝓝 x,
  ∀ z p : ℂ, z+p = y → p ≠ 0 → C.RegularAt z p →
    ∀ u : Circle, C.RegularAt x (u : ℂ) → (C.L (x+(u : ℂ)) \ C.L y).Nonempty

/-- The full open domain of a particular regular word, not a chosen interval. -/
def Cover.poseDomain (C : Cover) (x : ℂ) (W : Tables.Word) : Set Circle :=
  {t | C.good x t ∧ C.word x t = W}

theorem Cover.eventually_good (C : Cover) (x : ℂ) : ∀ᶠ t in residual Circle, C.good x t :=
  Filter.eventually_all.mpr fun k => C.eventually_regular x (hex k)

theorem Cover.isOpen_poseDomain (C : Cover) (x : ℂ) (W : Tables.Word) :
    IsOpen (C.poseDomain x W) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro t ⟨ht, rfl⟩
  have hk (k : Fin 6) : ∀ᶠ s in 𝓝 t, C.word x s k = C.word x t k :=
    (C.regularAt_turn_iff x (hex k) t).mp (ht k)
  have hw : ∀ᶠ s in 𝓝 t, C.word x s = C.word x t :=
    (Filter.eventually_all.mpr hk).mono fun _ h => funext h
  filter_upwards [eventually_eventually_nhds.mpr hw] with s hs
  refine ⟨fun k => (C.regularAt_turn_iff x (hex k) s).mpr ?_, hs.self_of_nhds⟩
  exact hs.mono fun v hv => congrFun (hv.trans hs.self_of_nhds.symm) k

namespace Transition
open Complex Flower

local instance : Nontrivial Circle := ⟨⟨_, _, Circle.neg_ne_self 1⟩⟩

/-- For a moving nonzero radius and a fixed nonzero bar, at most two
rotations are parallel. In particular the transverse rotations are residual. -/
theorem eventually_det_ne {p v : ℂ} (hp : p ≠ 0) (hv : v ≠ 0) :
    ∀ᶠ t : Circle in residual Circle, (star ((t : ℂ)*p)*v).im ≠ 0 := by
  classical
  let f (t : Circle) := star ((t : ℂ)*p)*v
  change ∀ᶠ t in residual Circle, (f t).im ≠ 0
  by_cases h : ∃ s, (f s).im = 0
  · obtain ⟨s, hs⟩ := h
    have inj : Function.Injective f := fun _ _ e =>
      Circle.ext (mul_right_cancel₀ hp (star_injective (mul_right_cancel₀ hv e)))
    have hsq (t : Circle) (ht : (f t).im = 0) : (f t)^2 = (normSq p * normSq v : ℝ) := by
      calc (f t)^2 = (normSq (f t) : ℂ) := by
             rw [normSq_eq_conj_mul_self, conj_eq_iff_im.mpr ht, sq]
           _ = _ := by simp [f, normSq_mul]
    have away (a : Circle) : ∀ᶠ t in residual Circle, t ≠ a :=
      residual_of_dense_open isOpen_compl_singleton (dense_compl_singleton a)
    filter_upwards [away s, away (-s)] with t hts htn ht
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq t ht).trans (hsq s hs).symm) with e | e
    · exact hts (inj e)
    · exact htn (inj (e.trans (by simp [f])))
  · exact .of_forall fun t ht => h ⟨t, ht⟩

/-- Actual centers at the limiting turn: six feet followed by the hub. -/
noncomputable def wheel (x : ℂ) (s : Circle) : Fin 7 → ℂ := Fin.lastCases x (foot x s)

@[simp] theorem wheel_hub (x : ℂ) (s : Circle) : wheel x s 6 = x := rfl
@[simp] theorem wheel_rim (x : ℂ) (s : Circle) (i : Fin 6) :
    wheel x s i.castSucc = foot x s i := Fin.lastCases_castSucc i

/-- All of the table's declared returns are genuine limiting coincidences. -/
theorem wheel_return (x : ℂ) (s : Circle) (r : Tables.Return) :
    wheel x s r.row + (dir s r.col : ℂ) = wheel x s r.dest := by
  cases r with
  | hub i => simp [Tables.Return.row, Tables.Return.col, Tables.Return.dest, foot]
  | back i => simp [Tables.Return.row, Tables.Return.col, Tables.Return.dest, foot, dir, hex_opp]
  | next i => simpa [Tables.Return.row, Tables.Return.col, Tables.Return.dest] using foot_next x s i
  | prev i => simpa [Tables.Return.row, Tables.Return.col, Tables.Return.dest] using foot_prev x s i

/-- An incoming list at a return fits inside the limiting list, but cannot
contain any regular outgoing unit-rim list there. -/
def Arrival (C : Cover) (p : Fin 7 → ℂ) (r : Tables.Return) (t : Circle) : Prop :=
  C.word (p r.row) t r.col ⊆ C.L (p r.dest) ∧ ∀ v : Circle, C.RegularAt (p r.dest) (v : ℂ) →
    (C.L (p r.dest + (v : ℂ)) \ C.word (p r.row) t r.col).Nonempty

/-- Single-pose conditions. The same `t` is used at every fixed row. -/
structure Prepared (C : Cover) (p : Fin 7 → ℂ) (t : Circle) : Prop where
  good : ∀ i, C.good (p i) t
  transverse : ∀ i j k, p j ≠ p i → (star (dir t k : ℂ) * (p j-p i)).im ≠ 0
  arrive : ∀ r, Arrival C p r t

/-- Arbitrarily close to the cluster direction there are common turns in the
word's own domain passing all the tests. Upper closedness and the return
filter are pulled back at limiting coincidences, independently of the word. -/
theorem frequently_prepared (C : Cover) (hr : C.ReturnFilter) {x : ℂ} {s : Circle} {W : Tables.Word}
    (hW : s ∈ closure (C.poseDomain x W)) :
    ∃ᶠ t in 𝓝 s, t ∈ C.poseDomain x W ∧ Prepared C (wheel x s) t := by
  classical
  let p := wheel x s
  let G := {t : Circle | (∀ i, C.good (p i) t) ∧
    ∀ i j k, p j ≠ p i → (star (dir t k : ℂ) * (p j-p i)).im ≠ 0}
  have hg : G ∈ residual Circle := by
    apply Filter.Eventually.and (Filter.eventually_all.mpr (fun i => C.eventually_good (p i)))
    apply Filter.eventually_all.mpr; intro i
    apply Filter.eventually_all.mpr; intro j
    apply Filter.eventually_all.mpr; intro k
    by_cases he : p j = p i
    · exact .of_forall fun _ h => (h he).elim
    · exact (eventually_det_ne (Circle.coe_ne_zero (hex k)) (sub_ne_zero.mpr he)).mono
        fun _ ht _ => ht
  have hs : s ∈ closure (C.poseDomain x W ∩ G) := closure_minimal
    ((dense_of_mem_residual hg).open_subset_closure_inter (C.isOpen_poseDomain x W)) isClosed_closure hW
  have near : ∀ᶠ t in 𝓝 s, ∀ r : Tables.Return,
      C.RegularAt (p r.row) (dir t r.col : ℂ) → Arrival C p r t := by
    let : Finite Tables.Return := Finite.of_surjective
      (Sum.elim (Sum.elim Tables.Return.hub Tables.Return.back)
        (Sum.elim Tables.Return.next Tables.Return.prev)) (by
          rintro (i | i | i | i)
          · exact ⟨.inl (.inl i), rfl⟩
          · exact ⟨.inl (.inr i), rfl⟩
          · exact ⟨.inr (.inl i), rfl⟩
          · exact ⟨.inr (.inr i), rfl⟩)
    apply Filter.eventually_all.mpr; intro r
    have hc : Continuous (fun t => p r.row + (dir t r.col : ℂ)) := by unfold dir; fun_prop
    have hlim : Tendsto (fun t => p r.row + (dir t r.col : ℂ)) (𝓝 s) (𝓝 (p r.dest)) := by
      simpa only [p, wheel_return] using hc.tendsto s
    filter_upwards [hlim.eventually (C.upper _), hlim.eventually (hr _)] with t hsub hret hreg
    exact ⟨hsub, hret _ _ rfl (Circle.coe_ne_zero _) hreg⟩
  apply ((mem_closure_iff_frequently.mp hs).and_eventually near).mono
  rintro t ⟨⟨ht, hgood, hbar⟩, hret⟩
  exact ⟨ht, hgood, hbar, fun r => hret r (hgood _ _)⟩

end Transition
end Erdos508.Geometry
