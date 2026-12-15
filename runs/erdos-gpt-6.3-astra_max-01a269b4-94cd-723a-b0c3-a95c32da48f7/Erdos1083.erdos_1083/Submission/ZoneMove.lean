import Submission.Ultra
import Submission.Growth
import Submission.Covering
import Submission.Pull
import Submission.ChooseGeneric

/-! # Zone moves from avoidance of hyperplanes and dark cones -/
noncomputable section
namespace Erdos1083
open Filter Module
variable {I E : Type} [Fintype I]

def Dark (n : ℕ) (B : LinearMap.BilinForm ℝ (I → ℝ)) (W : Plane I ℝ) (v : Fin (n+1) → I → ℝ) : Prop :=
  (∀ j, v j ∈ W) ∧ ∀ t : Fin (n+1) → ℝ, (∀ j, 0 ≤ t j) →
    B (∑ j, t j • v j) (∑ j, t j • v j) ≤ 0

def Inside (n : ℕ) (v : Fin (n+1) → I → ℝ) (z : I → ℝ) : Prop :=
  ∃ t : Fin (n+1) → ℝ, (∀ j, 0 ≤ t j) ∧ ∑ j, t j • v j = z

namespace ZoneMove

/-- A bound valid for every part of `t` captured by a test `P`. -/
private def Sparse (t : Finset E) (ρ : ℝ) (P : E → Prop) : Prop :=
  ∀ r ⊆ t, (∀ e ∈ r, P e) → count r ≤ ρ * count t

/-- If some admissible test captured positive mass on the band, we could choose
one such test at each index and extend the captured set to a wide ultrafilter.
Taking the mass threshold to be `ρ * c` gives sparsity on every `c`-dense part. -/
private lemma sparse_on_band {A : Type} {U : Ultrafilter ℕ} {s : ℕ → Finset E}
    (hs : ∀ᶠ k in (U : Filter ℕ), (s k).Nonempty) (S : Set (ℕ × E))
    (ok : ℕ → A → Prop) (bad : ℕ → A → E → Prop)
    (avoid : ∀ V : Ultrafilter (ℕ × E), Wide U s V → S ∈ (V : Filter (ℕ × E)) →
      ∀ u : ℕ → A, (∀ᶠ j in (V : Filter (ℕ × E)), ok j.1 (u j.1)) →
        (∀ᶠ j in (V : Filter (ℕ × E)), bad j.1 (u j.1) j.2) → False)
    {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) :
    ∀ᶠ k in (U : Filter ℕ), ∀ t : Finset E, t ⊆ s k → (∀ e ∈ t, (k,e) ∈ S) →
      c * count (s k) ≤ count t → ∀ a, ok k a → Sparse t ρ (bad k a) := by
  classical
  have hsmall : ∀ᶠ k in (U : Filter ℕ), ∀ a, ok k a →
      count ((s k).filter fun e => (k,e) ∈ S ∧ bad k a e) ≤ ρ * c * count (s k) := by
    by_contra h
    have hbad : ∀ᶠ k in (U : Filter ℕ), ∃ a, ok k a ∧
        ρ * c * count (s k) < count ((s k).filter fun e => (k,e) ∈ S ∧ bad k a e) := by
      filter_upwards [Ultrafilter.eventually_not.mpr h] with k hk
      push Not at hk
      exact hk
    obtain ⟨u, hu⟩ := hbad.choice
    have hm : Mass U s {j | j ∈ S ∧ bad j.1 (u j.1) j.2} :=
      ⟨ρ * c, mul_pos hρ hc, hu.mono fun k hk => by
        simpa only [count, Set.mem_ofPred_eq] using hk.2.le⟩
    obtain ⟨V, hV, hmem⟩ := hm.exists_wide hs
    exact avoid V hV (mem_of_superset hmem fun _ hj => hj.1) u
      (hV.eventually (hu.mono fun _ hk => hk.1)) (mem_of_superset hmem fun _ hj => hj.2)
  filter_upwards [hsmall] with k hk
  intro t hts ht hct a ha r hrt hr
  calc
    count r ≤ count ((s k).filter fun e => (k,e) ∈ S ∧ bad k a e) := by
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro e he
      exact Finset.mem_filter.mpr ⟨hts (hrt he), ht e (hrt he), hr e he⟩
    _ ≤ ρ * c * count (s k) := hk a ha
    _ ≤ ρ * count t := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hct hρ.le

private lemma Sparse.filter {t : Finset E} {ρ : ℝ} {P Q : E → Prop} [DecidablePred Q]
    (h : Sparse t ρ P) (hQ : ∀ e ∈ t, Q e → P e) :
    count (t.filter Q) ≤ ρ * count t := by
  refine h _ (Finset.filter_subset _ _) ?_
  intro e he
  obtain ⟨he, hq⟩ := Finset.mem_filter.mp he
  exact hQ e he hq

private lemma restrict_nd {B : LinearMap.BilinForm ℝ (I → ℝ)} {W : Plane I ℝ}
    (h : W ⊓ ann B W = ⊥) : (B.restrict W).Nondegenerate := by
  apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
  intro x hx
  have hx' : (x : I → ℝ) ∈ W ⊓ ann B W :=
    ⟨x.property, mem_ann.mpr fun y hy => hx ⟨y, hy⟩⟩
  rw [h, Submodule.mem_bot] at hx'
  exact Submodule.coe_eq_zero.mp hx'

/-- Duality on `W` represents a hyperplane by an ambient vector of `W`.
The inclusion of `W` preserves the sums defining a cone. -/
private lemma toxic_capture {n : ℕ} {B : LinearMap.BilinForm ℝ (I → ℝ)} {W : Plane I ℝ}
    (hnd : (B.restrict W).Nondegenerate) {R : Set W} (hR : Cut.Toxic n (B.restrict W) R) :
    (∃ u : I → ℝ, (u ∈ W ∧ u ≠ 0) ∧ ∀ x ∈ R, B u x = 0) ∨
    ∃ v, Dark n B W v ∧ ∀ x ∈ R, Inside n v x := by
  rcases hR with ⟨f, hf, hsub⟩ | ⟨v, hv, hsub⟩
  · obtain ⟨u, rfl⟩ := ((B.restrict W).toDual hnd).surjective f
    refine Or.inl ⟨u, ⟨u.property, ?_⟩, hsub⟩
    intro hu
    apply hf
    rw [Submodule.coe_eq_zero.mp hu, map_zero]
  · let v' : Fin (n+1) → I → ℝ := fun i => v i
    have hsum (t : Fin (n+1) → ℝ) :
        ∑ i, t i • v' i = ((∑ i, t i • v i : W) : I → ℝ) := by
      simp only [v', Submodule.coe_sum, Submodule.coe_smul_of_tower]
    refine Or.inr ⟨v', ⟨fun i => (v i).property, ?_⟩, ?_⟩
    · intro t ht
      rw [hsum]
      exact hv t ht
    · intro x hx
      obtain ⟨t, ht, he⟩ := hsub x hx
      refine ⟨t, ht, ?_⟩
      rw [hsum, he]

/-- Apply the cutting inside a single nondegenerate subspace, keeping the
original endpoint labels in the savings. -/
private lemma saves_of_sparse {n m : ℕ} {δ ρ : ℝ} (pull : Cut.ZonePull n m δ ρ)
    {X Y : Type} (α : E → X) (β : E → Y) {B : LinearMap.BilinForm ℝ (I → ℝ)}
    (hb : B.IsSymm) (W : Plane I ℝ) (z : X → I → ℝ) (w : Y → I → ℝ)
    {t : Finset E} (ht : t.Nonempty) (hdim : finrank ℝ W = n+1) (hrad : W ⊓ ann B W = ⊥)
    (hp : ∀ e ∈ t, z (α e) ∈ W ∧ B (z (α e)) (z (α e)) = -1 ∧
      w (β e) ∈ W ∧ w (β e) ≠ 0 ∧ B (w (β e)) (z (α e)) = 0)
    (hi : ∀ e f, e ∈ t → f ∈ t → w (β e) = w (β f) → β e = β f)
    (hl : ∀ u, u ∈ W ∧ u ≠ 0 → Sparse t ρ (fun e => B u (z (α e)) = 0))
    (hr : ∀ u, u ∈ W ∧ u ≠ 0 → Sparse t ρ (fun e => B u (w (β e)) = 0))
    (hd : ∀ v, Dark n B W v → Sparse t ρ (fun e => Inside n v (z (α e)))) :
    ∃ r, Saves α β t r m δ (n-1) 0 (n-2) := by
  classical
  have hnd := restrict_nd hrad
  let dual := (B.restrict W).toDual hnd
  -- The endpoint vectors need only lie in W on the chosen edges.
  let clip (x : I → ℝ) : W := if h : x ∈ W then ⟨x, h⟩ else 0
  have hclip {x : I → ℝ} (h : x ∈ W) : (clip x : I → ℝ) = x := by simp [clip, h]
  let z' : X → W := fun x => clip (z x)
  let w' : Y → W := fun y => clip (w y)
  have hz (e) (he : e ∈ t) : (z' (α e) : I → ℝ) = z (α e) := hclip (hp e he).1
  have hw (e) (he : e ∈ t) : (w' (β e) : I → ℝ) = w (β e) := hclip (hp e he).2.2.1
  refine pull hdim (B.restrict W) (hb.restrict W) hnd α β z' (fun y => dual (w' y)) t ht
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro x hx y hy heq
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hy
    have heq' : w' (β e) = w' (β f) := dual.injective heq
    apply hi e f he hf
    rw [← hw e he, ← hw f hf, heq']
  · intro e he
    exact dual.map_ne_zero_iff.mpr fun h0 =>
      (hp e he).2.2.2.1 ((hw e he).symm.trans (Submodule.coe_eq_zero.mpr h0))
  · intro e he
    change B (z' (α e)) (z' (α e)) < 0
    rw [hz e he, (hp e he).2.1]
    norm_num
  · intro e he
    change B (w' (β e)) (z' (α e)) = 0
    rw [hw e he, hz e he]
    exact (hp e he).2.2.2.2
  · intro R hR
    rcases toxic_capture hnd hR with ⟨u, hu, hsub⟩ | ⟨v, hv, hsub⟩
    · refine (hl u hu).filter ?_
      intro e he heR
      rw [← hz e he]
      exact hsub _ heR
    · refine (hd v hv).filter ?_
      intro e he heR
      rw [← hz e he]
      exact hsub _ heR
  · intro v hv
    refine (hr v ⟨v.property, fun h => hv (Submodule.coe_eq_zero.mp h)⟩).filter ?_
    intro e he hzero
    rw [← hw e he, hb.eq]
    exact hzero

/-- The zone cutting is available at all sufficiently large dyadic scales. -/
private lemma eventually_pull {n : ℕ} (hn : 2 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ j : ℕ in atTop, ∃ ρ : ℝ, 0 < ρ ∧ Cut.ZonePull n (2^j) δ ρ := by
  obtain ⟨C, hg⟩ := Cut.trace_growth hn
  have ht : Tendsto (fun j : ℕ => (2 : ℕ)^j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hpow : Tendsto (fun m : ℕ => (m : ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Cut.covering hn hg hδ), ht.eventually_ge_atTop 1,
    ht.eventually (hpow.eventually_ge_atTop 64)] with j hc hm h64
  obtain ⟨η, hη, k, hcover⟩ := hc
  exact Cut.zone_pull hn hm h64 hη hcover

end ZoneMove

open ZoneMove in
/-- Bad bands cannot be captured by any one test. -/
lemma move_zone {U : Ultrafilter ℕ} {s : ℕ → Finset E} {V : Ultrafilter (ℕ × E)}
    {α β : E → Plane I ℝ} {n : ℕ} (hn : 2 ≤ n) (hs : ∀ᶠ k in (U : Filter ℕ), (s k).Nonempty)
    (B : LinearMap.BilinForm ℝ (I → ℝ)) (hb : B.IsSymm)
    (W : ℕ → Plane I ℝ) (z w : ℕ → Plane I ℝ → I → ℝ)
    (S : Set (ℕ × E)) (hS : S ∈ (V : Filter (ℕ × E)))
    (hp : ∀ k e, (k,e) ∈ S → finrank ℝ (W k) = n + 1 ∧
      W k ⊓ ann B (W k) = ⊥ ∧ z k (α e) ∈ W k ∧ B (z k (α e)) (z k (α e)) = -1 ∧
      w k (β e) ∈ W k ∧ w k (β e) ≠ 0 ∧ B (w k (β e)) (z k (α e)) = 0)
    (hi : ∀ k e f, (k,e) ∈ S → (k,f) ∈ S → w k (β e) = w k (β f) → β e = β f)
    (hh : ∀ (V' : Ultrafilter (ℕ × E)), Wide U s V' → S ∈ (V' : Filter (ℕ × E)) →
      ∀ u : ℕ → I → ℝ, (∀ᶠ j in (V' : Filter (ℕ × E)), u j.1 ∈ W j.1 ∧ u j.1 ≠ 0) →
        (∀ᶠ j in (V' : Filter (ℕ × E)), B (u j.1) (z j.1 (α j.2)) ≠ 0) ∧
        (∀ᶠ j in (V' : Filter (ℕ × E)), B (u j.1) (w j.1 (β j.2)) ≠ 0))
    (hd : ∀ (V' : Ultrafilter (ℕ × E)), Wide U s V' → S ∈ (V' : Filter (ℕ × E)) →
      ∀ v : ℕ → Fin (n+1) → I → ℝ,
      (∀ᶠ j in (V' : Filter (ℕ × E)), Dark n B (W j.1) (v j.1) ∧ Inside n (v j.1) (z j.1 (α j.2))) → False) :
    Move α β U s V (n-1) 0 (n-2) := by
  refine ⟨S, hS, fun δ hδ => ?_⟩
  filter_upwards [eventually_pull hn hδ] with j hj
  obtain ⟨ρ, hρ, pull⟩ := hj
  intro c hc
  let ok (k : ℕ) (u : I → ℝ) := u ∈ W k ∧ u ≠ 0
  have hl := sparse_on_band hs S ok (fun k u e => B u (z k (α e)) = 0)
    (fun V' hV' hS' u hu => Ultrafilter.eventually_not.mp (hh V' hV' hS' u hu).1) hρ hc
  have hr := sparse_on_band hs S ok (fun k u e => B u (w k (β e)) = 0)
    (fun V' hV' hS' u hu => Ultrafilter.eventually_not.mp (hh V' hV' hS' u hu).2) hρ hc
  have hv := sparse_on_band hs S (fun k v => Dark n B (W k) v)
    (fun k v e => Inside n v (z k (α e)))
    (fun V' hV' hS' v hdk hin => hd V' hV' hS' v (hdk.and hin)) hρ hc
  filter_upwards [hl, hr, hv] with k hleft hright hcone
  intro t hts ht hct hne
  have hpt (e) (he : e ∈ t) := hp k e (ht e he)
  obtain ⟨a, ha⟩ := hne
  have hsave := saves_of_sparse pull α β hb (W k) (z k) (w k) (t := t) ⟨a, ha⟩
    (hpt a ha).1 (hpt a ha).2.1 (fun e he => (hpt e he).2.2)
    (fun e f he hf => hi k e f (ht e he) (ht f hf))
    (hleft t hts ht hct) (hright t hts ht hct) (hcone t hts ht hct)
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hsave

end Erdos1083
