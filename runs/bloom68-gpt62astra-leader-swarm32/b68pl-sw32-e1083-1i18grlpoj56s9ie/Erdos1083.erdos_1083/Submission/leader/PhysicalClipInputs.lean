import Submission.CongruenceClipping
import Submission.SplitAxis
import Submission.CloudInputs

/-! # Hereditary physical clipping inputs for polarized point and ray charges -/

namespace Erdos1083.PhysicalClipInputs

open CongruenceClipping SphericalCoordinates ExceptionalCover CloudCharge

variable {ι X Γ : Type*} {k : Type} {n : ℕ} [Field k] {Q : Finset X} {act : Γ → X → X}

/-- The sharp toll at any angular degree (in particular at the wall degree `2*D+1`). -/
theorem ray_toll {r D m n : ℕ} (hd : 2 ≤ n) (h : r ≤ m*D^(n-2)) : r*D ≤ m*D^(n-1) := by
  calc
    _ ≤ (m*D^(n-2))*D := Nat.mul_le_mul_right _ h
    _ = _ := by rw [Nat.mul_assoc, ← pow_succ, show n-2+1 = n-1 by omega]

/-- At intrinsic dimension three one may keep the same `m` all the way through the high-motion clip:
the physical threshold `n^(2/3+θ)` fits inside the ordinary (and hence angular) degree. -/
theorem floor_threshold_le {n : ℕ} {θ ξ : ℝ} (hn : 1 ≤ n) (hθ : θ ≤ ξ) :
    ⌊(n:ℝ) ^ (2/3+θ)⌋₊ ≤ ⌈(n:ℝ) ^ (2/3+ξ)⌉₊ :=
  (Nat.floor_le_ceil _).trans (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith)))

/-- The target-first constant coordinate tuple on the untranslated secant or any of its normalizations. -/
def splitRay (ρ : ℝ →+* k) (C : Chart n Q act) (p q : X × X) (t : k) : Fin n ⊕ Fin n → k :=
  Sum.elim (t • (C.b ρ q - C.b ρ p)) (t • (C.a ρ q - C.a ρ p))

theorem normalized_splitRay (ρ : ℝ →+* k) (C : Chart n Q act) (p : X × X) {Z : Finset ι}
    (tag : ι → X × X) (c : ι → k) (hc : ∀i∈Z,c i≠0) :
    Normalized (fun i => splitRay ρ C p (tag i) (c i) ∘ Sum.inr) (fun i => splitRay ρ C p (tag i) (c i) ∘ Sum.inl)
      (fun i => C.a ρ (tag i) - C.a ρ p) (fun i => C.b ρ (tag i) - C.b ρ p) Z :=
  fun i hi => ⟨c i,hc i hi,rfl,rfl⟩

/-- Underlying affine tuple in the physical sampling order, so `(raw C q-raw C p)` is the
unreflected intrinsic ray input. -/
def raw (C : Chart n Q act) (q : X × X) : Fin n ⊕ Fin n → ℝ := Sum.elim (C.y q).ofLp (C.x q).ofLp

theorem normalized_raw (ρ : ℝ →+* k) (C : Chart n Q act) (p : X × X) {Z : Finset ι}
    (tag : ι → X × X) (u : ι → Fin n ⊕ Fin n → k)
    (h : ∀ i∈Z, ∃ c : k, c≠0 ∧ u i = c • (ρ ∘ (raw C (tag i)-raw C p))) :
    Normalized (fun i => u i ∘ Sum.inr) (fun i => u i ∘ Sum.inl)
      (fun i => C.a ρ (tag i)-C.a ρ p) (fun i => C.b ρ (tag i)-C.b ρ p) Z := by
  intro i hi
  obtain ⟨c,hc,hu⟩ := h i hi
  refine ⟨c,hc,?_,?_⟩ <;> ext j <;> simp [hu,raw,Chart.a,Chart.b]

/-- The very same directions as the reversed secants of `pairPoint` in angular rank. -/
theorem raw_spherical {Q : Finset (E (n+1))} (hu : UnitCloud Q) {R : Frame n} (hg : Good R Q)
    (p q : E (n+1) × E (n+1)) : raw (spherical hu hg) q - raw (spherical hu hg) p =
      (pairPoint R q - pairPoint R p) ∘ Sum.swap := by
  funext j; cases j <;> rfl

/-- High-AG point clipping on arbitrary tags in `A×B` and every further subbag. -/
theorem point (ρ : ℝ →+* k) (C : Chart n Q act) {A B : Finset X} (hA : A⊆Q) (hB : B⊆Q)
    {Z : Finset ι} (tag : ι → X × X) (hinj : Set.InjOn tag ↑Z) (hz : ∀ i∈Z, tag i∈A×ˢB)
    {D m : ℕ} (hbudget : min A.card B.card ≤ m*D^(n-1)) :
    PointClip Z (C.a ρ ∘ tag) (C.b ρ ∘ tag) D m := by
  intro U hU hnull
  refine (C.point_cap ρ tag (hinj.mono hU) hA hB (fun i hi => hz i (hU hi)) ?_).trans hbudget
  exact hnull

/-- Reflected target zero, never a reflection of the whole translated cloud. -/
theorem root (ρ : ℝ →+* k) (C : Chart (n+1) Q act) {A B : Finset X} (hA : A⊆Q) (hB : B⊆Q)
    {Z : Finset ι} (tag : ι → X × X) (hinj : Set.InjOn tag ↑Z) (hz : ∀ i∈Z, tag i∈A×ˢB)
    {D m : ℕ} (hbudget : min A.card B.card ≤ m*D^n) :
    PointClip Z (C.a ρ ∘ tag) (fun i => Fin.cons (-(C.b ρ (tag i) 0)) (Fin.tail (C.b ρ (tag i)))) D m := by
  let J := C.reorient (.refl ℝ _) (SplitAxis.flip 0)
  have he : (J.b ρ ∘ tag) = (fun i => Fin.cons (-(C.b ρ (tag i) 0)) (Fin.tail (C.b ρ (tag i)))) :=
    funext fun i => SplitAxis.map_flip_zero ρ _
  rw [← he]
  exact point ρ J hA hB tag hinj hz (by simpa only [Nat.add_sub_cancel] using hbudget)

/-- Ray clipping in every intrinsic dimension above three; no deleted edges, no motion threshold. -/
theorem rays (ρ : ℝ →+* k) (C : Chart n Q act) (p : X × X) (hp : p∈Q×ˢQ)
    {Z : Finset ι} (tag : ι → X × X) (hinj : Set.InjOn tag ↑Z) (hz : ∀ i∈Z, tag i∈Q×ˢQ)
    (u : ι → Fin n ⊕ Fin n → k)
    (hnorm : Normalized (fun i => u i ∘ Sum.inr) (fun i => u i ∘ Sum.inl)
      (fun i => C.a ρ (tag i)-C.a ρ p) (fun i => C.b ρ (tag i)-C.b ρ p) Z)
    {D m : ℕ} (hd : 2≤n) (hbudget : Q.card ≤ m*D^(n-2)) : RayClip Z u D m := by
  intro U hU hnull
  have h := C.ray_source_cap ρ hp tag (hinj.mono hU) (fun i hi => hz i (hU hi))
    (fun i => u i ∘ Sum.inr) (fun i => u i ∘ Sum.inl) (fun i hi => hnorm i (hU hi))
    (fun i hi r j hj s => hnull i hi j hj r s)
  exact ray_toll hd (h.trans hbudget)

/-- Ray clipping in the actual unhit angular candidate row left by the finite global motion cover. -/
theorem low (ρ : ℝ →+* k) (C : Chart n Q act) (p : X × X) (hp : p∈Q×ˢQ) {High : Γ → Prop} {T : ℕ}
    {Z : Finset ι} (tag : ι → X × X) (hinj : Set.InjOn tag ↑Z) (hz : ∀ i∈Z, tag i ∈ unhit Q act High p)
    (hlow : ∀ H, ¬ High H → mass Q Q (act H) ≤ T) (u : ι → Fin n ⊕ Fin n → k)
    (hnorm : Normalized (fun i => u i ∘ Sum.inr) (fun i => u i ∘ Sum.inl)
      (fun i => C.a ρ (tag i)-C.a ρ p) (fun i => C.b ρ (tag i)-C.b ρ p) Z)
    {D m : ℕ} (hd : 2≤n) (hbudget : T ≤ m*D^(n-2)) : RayClip Z u D m := by
  intro U hU hnull
  have h := C.ray_low_cap ρ hp tag (hinj.mono hU) (fun i hi => hz i (hU hi)) hlow
    (fun i => u i ∘ Sum.inr) (fun i => u i ∘ Sum.inl) (fun i hi => hnorm i (hU hi))
    (fun i hi r j hj s => hnull i hi j hj r s)
  exact ray_toll hd (h.trans hbudget)


/-- In intrinsic dimension three, the actual inclusive real high threshold has an affordable
angular clip at every degree at least the ceiling of the threshold. Uses the same `highAt` and
`unhit` as the global finite second-moment cover. -/
theorem low_three (ρ : ℝ →+* k) (C : Chart 3 Q act) (p : X × X) (hp : p∈Q×ˢQ)
    {N D m : ℕ} {θ ξ : ℝ} (hN : 1 ≤ N) (hθ : θ ≤ ξ) (hd : ⌈(N : ℝ) ^ (2/3+ξ)⌉₊ ≤ D) (hm : 1 ≤ m)
    {Z : Finset ι} (tag : ι → X × X) (hinj : Set.InjOn tag ↑Z)
    (hz : ∀i∈Z,tag i∈unhit Q act (highAt Q act ((N:ℝ)^(2/3+θ))) p)
    (u : ι → Fin 3 ⊕ Fin 3 → k)
    (hnorm : Normalized (fun i => u i ∘ Sum.inr) (fun i => u i ∘ Sum.inl)
      (fun i => C.a ρ (tag i)-C.a ρ p) (fun i => C.b ρ (tag i)-C.b ρ p) Z) : RayClip Z u D m := by
  refine low ρ C p hp tag hinj hz (low_le_floor Q act _) u hnorm (by decide) ?_
  simpa only [Nat.reduceSub, pow_one] using ((floor_threshold_le hN hθ).trans hd).trans (Nat.le_mul_of_pos_left D hm)

end Erdos1083.PhysicalClipInputs
