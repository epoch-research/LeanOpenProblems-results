import Submission.NearUniform
import Submission.GateTail11

/-! # The coarse target partition for sparse graph activation

The numerical gate need only cover neighborhoods in a coarse partition of targets.
Its exponent can be fixed independently of both the fine signature and the requested
accuracy. The construction of the covering neighborhoods is entirely deterministic.
-/
namespace Erdos66.NearCover
open Finset MeasureTheory ProbabilityTheory

variable {T K C : Type*}

/-- A finite family of neighborhoods chosen by a coarse code of each target. -/
structure Data (T K C : Type*) where
  codes : Finset C
  code : T → C
  nb : C → K → Finset K

/-- Common coarse geometry and degree/probability bounds. `w` may be oriented; both
endpoints must see the other in their coarse neighborhoods. -/
structure Controls (D : Data T K C) (s : Finset T) (V : Finset K)
    (w : T → V → V → ℝ) (q : K → ℝ) (d p : ℝ) : Prop where
  valid : ∀ n ∈ s, D.code n ∈ D.codes
  covers : ∀ n ∈ s, ∀ u v, w n u v ≠ 0 → ↑u ∈ D.nb (D.code n) v ∧ ↑v ∈ D.nb (D.code n) u
  degree : ∀ t ∈ D.codes, ∀ u ∈ V, ((D.nb t u).card : ℝ) ≤ d
  cap : ∀ t ∈ D.codes, ∀ u ∈ V, ∀ v ∈ D.nb t u, q v ≤ p

/-- A bad assignment for the coarse degree gate. Only the code family enters the union. -/
def Data.fail (D : Data T K C) (V : Finset K) (m : ℕ) : Set (K → Bool) :=
  ⋃ t ∈ D.codes, GateTail.fail (fun i : K ↦ {x : K → Bool | x i = true}) V (D.nb t) m

theorem Controls.nbrMass_le {D : Data T K C} {s : Finset T} {V : Finset K}
    {w : T → V → V → ℝ} {q : K → ℝ} {d p : ℝ} (h : Controls D s V w q d p)
    {n : T} (hn : n ∈ s) (u : V) (hp : 0 ≤ p) :
    NearUniform.nbrMass (fun j : V ↦ q j) (w n) u ≤ d*p := by
  let e := NearUniform.nbr (w n) u
  have hm (j : V) (hj : j ∈ e) : j.val ∈ D.nb (D.code n) u :=
    (h.covers n hn u j (mem_filter.mp hj).2).2
  have hc : e.card ≤ (D.nb (D.code n) u).card :=
    card_le_card_of_injOn Subtype.val (fun j hj ↦ hm j hj) Subtype.val_injective.injOn
  calc
    _ ≤ ∑ _j ∈ e, p := sum_le_sum fun j hj ↦ h.cap _ (h.valid n hn) u u.2 j (hm j hj)
    _ = e.card * p := by simp [nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (h.degree _ (h.valid n hn) u u.2)) hp

/-- Every incoming active column is capped simultaneously, even though the fine weights
need not be determined by the coarse code. -/
theorem Controls.gate {D : Data T K C} {s : Finset T} {V : Finset K}
    {w : T → V → V → ℝ} {q : K → ℝ} {d p : ℝ} (h : Controls D s V w q d p)
    {n : T} (hn : n ∈ s) {m : ℕ} {x : K → Bool} (hx : x ∉ D.fail V m) (v : V) :
    (univ.filter (fun u : V ↦ x u = true ∧ w n u v ≠ 0)).card ≤ m := by
  classical
  have hx' : x ∉ GateTail.fail (fun i : K ↦ {x : K → Bool | x i = true}) V (D.nb (D.code n)) m :=
    fun hx' ↦ hx (Set.mem_iUnion₂.mpr ⟨D.code n, h.valid n hn, hx'⟩)
  have hcnt := ((GateTail.not_mem_fail_iff _ _ _ _ _).mp hx' v v.2).le
  refine (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn).trans hcnt
  intro u hu
  obtain ⟨hu₁, hu₂⟩ := (mem_filter.mp hu).2
  apply (@mem_filter K (fun a ↦ x ∈ {y : K → Bool | y a = true}) (fun a ↦ Classical.propDecidable _) _ _).mpr
  exact ⟨(h.covers n hn u v hu₂).1, hu₁⟩

theorem Controls.measure_le {D : Data T K C} {s : Finset T} {V : Finset K}
    {w : T → V → V → ℝ} {q : K → ℝ} {d p : ℝ} (h : Controls D s V w q d p)
    {μ : Measure (K → Bool)} [IsFiniteMeasure μ]
    (hi : iIndepSet (fun i : K ↦ {x : K → Bool | x i = true}) μ)
    (hq : ∀ i, μ.real {x : K → Bool | x i = true} = q i) (m : ℕ) (hd : 0 ≤ d) (hp : 0 ≤ p) :
    μ.real (D.fail V m) ≤ ((D.codes.card : ℝ)*V.card)*(d*p)^m := by
  simpa only [Data.fail,mul_assoc] using GateTail.indep_coarse_union_le hi D.codes (fun _ ↦ V) D.nb m hp hd
    (vMax := V.card) (fun _ _ ↦ le_rfl) h.degree (fun t ht u hu i hi ↦ (hq i).le.trans (h.cap t ht u hu i hi))

end Erdos66.NearCover
