import Submission.PeakRounding773

/-! # Lifting small-lag peak graphs to the integer lag / continuous frequency group

The map below is an embedding everywhere, but is **not** globally additive in the lag.
On sums and differences of two lags from `[-2N,2N]`, `8*N<P` makes it exactly additive.
This gives actual sumsets, difference sets and energy, with no assumptions on fibers.
The final interface returns real `k.val/P` witnesses usable with `Bias` tube theorems.
-/

namespace Erdos773.PeakGrid
noncomputable section
open Finset Bias
open scoped Pointwise

abbrev Node (P : ℕ) := ZMod P × ZMod P
abbrev HostPoint := ℤ × UnitAddCircle

variable {N P : ℕ} [NeZero P]

/-- Use the signed lag representative and the additive frequency embedding. -/
def liftPoint : Node P ↪ HostPoint :=
  (⟨ZMod.valMinAbs, ZMod.injective_valMinAbs⟩ : ZMod P ↪ ℤ).prodMap
    ⟨ZMod.toAddCircle, ZMod.toAddCircle_injective P⟩

@[simp] theorem liftPoint_fst (p : Node P) : (liftPoint p).1 = p.1.valMinAbs := rfl
@[simp] theorem liftPoint_snd (p : Node P) : (liftPoint p).2 = ZMod.toAddCircle p.2 := rfl

def liftSet (S : Finset (Node P)) : Finset HostPoint := S.map liftPoint

@[simp] theorem card_liftSet (S : Finset (Node P)) : (liftSet S).card = S.card := card_map _

theorem liftSet_mono {A B : Finset (Node P)} (h : A ⊆ B) : liftSet A ⊆ liftSet B :=
  map_subset_map.mpr h

/-- Horizontal support only; the vertical fibers can be arbitrary. -/
def Restricted (N : ℕ) (S : Finset (Node P)) : Prop := ∀ p ∈ S, p.1.valMinAbs ∈ Bias.box (2*N)

theorem restricted_spectrum {f : ℤ → ℂ} {τ : ℝ} {S : Finset (Node P)}
    (hS : S ⊆ spectrum N P f τ) : Restricted N S := fun _ hp => (mem_spectrum.mp (hS hp)).1

theorem liftPoint_cast {h : ℤ} (hh : h ∈ Bias.box (2*N)) (hP : 4*N < P) (k : ZMod P) :
    liftPoint ((h : ZMod P), k) = (h, ZMod.toAddCircle k) :=
  Prod.ext (signed_cast_of_mem_box (by omega) hh) rfl

/-- A node over an original small integer lag is in the lifted set exactly when its
frequency has a grid preimage in the original set, at that same lag. -/
theorem mem_liftSet_iff {S : Finset (Node P)} {h : ℤ} (hh : h ∈ Bias.box (2*N))
    (hP : 4*N < P) {u : UnitAddCircle} :
    (h,u) ∈ liftSet S ↔ ∃ k : ZMod P, ((h : ZMod P), k) ∈ S ∧ ZMod.toAddCircle k = u := by
  constructor
  · intro hm
    obtain ⟨⟨l,k⟩, hs, he⟩ := mem_map.mp hm
    have hl : l.valMinAbs = h := congrArg Prod.fst he
    exact ⟨k, by simpa only [← hl, ZMod.coe_valMinAbs] using hs, congrArg Prod.snd he⟩
  · rintro ⟨k, hk, rfl⟩
    exact liftPoint_cast hh hP k ▸ mem_map_of_mem liftPoint hk

theorem liftPoint_add (hP : 8*N < P) {p q : Node P}
    (hp : p.1.valMinAbs ∈ Bias.box (2*N)) (hq : q.1.valMinAbs ∈ Bias.box (2*N)) :
    liftPoint (p+q) = liftPoint p + liftPoint q := by
  refine Prod.ext ?_ (map_add (ZMod.toAddCircle (N := P)) p.2 q.2)
  change (p.1 + q.1).valMinAbs = p.1.valMinAbs + q.1.valMinAbs
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨by simp, by simp only [mem_box] at *; omega, by simp only [mem_box] at *; omega⟩

theorem liftPoint_sub (hP : 8*N < P) {p q : Node P}
    (hp : p.1.valMinAbs ∈ Bias.box (2*N)) (hq : q.1.valMinAbs ∈ Bias.box (2*N)) :
    liftPoint (p-q) = liftPoint p - liftPoint q := by
  refine Prod.ext ?_ (map_sub (ZMod.toAddCircle (N := P)) p.2 q.2)
  change (p.1 - q.1).valMinAbs = p.1.valMinAbs - q.1.valMinAbs
  apply (ZMod.valMinAbs_spec _ _).mpr
  exact ⟨by simp, by simp only [mem_box] at *; omega, by simp only [mem_box] at *; omega⟩

/-- The actual lifted sumset, not just an inequality of sizes. -/
theorem liftSet_add (hP : 8*N < P) {A B : Finset (Node P)} (hA : Restricted N A)
    (hB : Restricted N B) : liftSet (A+B) = liftSet A + liftSet B := by
  ext x; constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_add.mp hz
    exact mem_add.mpr ⟨_, mem_map_of_mem _ hp, _, mem_map_of_mem _ hq,
      (liftPoint_add hP (hA _ hp) (hB _ hq)).symm⟩
  · intro hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_add.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hu
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hv
    exact mem_map.mpr ⟨p+q, add_mem_add hp hq, liftPoint_add hP (hA _ hp) (hB _ hq)⟩

theorem liftSet_sub (hP : 8*N < P) {A B : Finset (Node P)} (hA : Restricted N A)
    (hB : Restricted N B) : liftSet (A-B) = liftSet A - liftSet B := by
  ext x; constructor
  · intro hx
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hx
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_sub.mp hz
    exact mem_sub.mpr ⟨_, mem_map_of_mem _ hp, _, mem_map_of_mem _ hq,
      (liftPoint_sub hP (hA _ hp) (hB _ hq)).symm⟩
  · intro hx
    obtain ⟨u, hu, v, hv, rfl⟩ := mem_sub.mp hx
    obtain ⟨p, hp, rfl⟩ := mem_map.mp hu
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hv
    exact mem_map.mpr ⟨p-q, sub_mem_sub hp hq, liftPoint_sub hP (hA _ hp) (hB _ hq)⟩

theorem card_lift_add (hP : 8*N < P) {A B : Finset (Node P)} (hA : Restricted N A)
    (hB : Restricted N B) : (liftSet A + liftSet B).card = (A+B).card := by
  rw [← liftSet_add hP hA hB, card_liftSet]

theorem card_lift_sub (hP : 8*N < P) {A B : Finset (Node P)} (hA : Restricted N A)
    (hB : Restricted N B) : (liftSet A - liftSet B).card = (A-B).card := by
  rw [← liftSet_sub hP hA hB, card_liftSet]

/-- Preservation of joint additive quadruples for two (possibly different) subsets. -/
theorem addEnergy_lift (hP : 8*N < P) {A B : Finset (Node P)} (hA : Restricted N A)
    (hB : Restricted N B) : (liftSet A).addEnergy (liftSet B) = A.addEnergy B := by
  unfold addEnergy liftSet
  simp only [← prodMap_map_product, filter_map, card_map]
  apply congrArg Finset.card
  apply filter_congr
  rintro ⟨⟨a,c⟩,b,d⟩ h
  obtain ⟨⟨ha,hc⟩, hb, hd⟩ := (by simpa only [mem_product] using h : (a∈A ∧ c∈A) ∧ b∈B ∧ d∈B)
  change liftPoint a + liftPoint b = liftPoint c + liftPoint d ↔ a+b=c+d
  rw [← liftPoint_add hP (hA _ ha) (hB _ hb), ← liftPoint_add hP (hA _ hc) (hB _ hd),
    liftPoint.injective.eq_iff]

/-- A graph (at most one node per lag) stays a graph, in either direction. -/
theorem liftSet_graph_iff (S : Finset (Node P)) :
    Set.InjOn Prod.fst (liftSet S : Set HostPoint) ↔ Set.InjOn Prod.fst (S : Set (Node P)) := by
  constructor
  · intro h a ha b hb hab
    apply liftPoint.injective
    exact h (mem_map_of_mem _ ha) (mem_map_of_mem _ hb) (congrArg ZMod.valMinAbs hab)
  · intro h a ha b hb hab
    obtain ⟨p, hp, rfl⟩ := mem_map.mp ha
    obtain ⟨q, hq, rfl⟩ := mem_map.mp hb
    exact congrArg _ (h hp hq (ZMod.injective_valMinAbs hab))

/-- One rounded node per specified integer lag. Different lags may have unrelated
frequencies, and the specified peaks need not maximize their fibers. -/
def roundedGraph (P : ℕ) [NeZero P] (H : Finset ℤ) (θ : ℤ → ℝ) : Finset (Node P) :=
  H.image fun h : ℤ => ((h : ZMod P), rounded P (θ h))

theorem card_roundedGraph (H : Finset ℤ) (θ : ℤ → ℝ) (hH : H ⊆ Bias.box (2*N))
    (hP : 4*N < P) : (roundedGraph P H θ).card = H.card :=
  card_image_of_injOn fun _ hx _ hy he => cast_inj_box (by omega : 2*(2*N) < P)
    _ (hH hx) _ (hH hy) (congrArg Prod.fst he)

theorem roundedGraph_graph (H : Finset ℤ) (θ : ℤ → ℝ) (hH : H ⊆ Bias.box (2*N))
    (hP : 4*N < P) : Set.InjOn Prod.fst (roundedGraph P H θ : Set (Node P)) := by
  intro p hp q hq hpq
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
  have he : x = y := cast_inj_box (by omega : 2*(2*N) < P) _ (hH hx) _ (hH hy) hpq
  rw [he]

theorem roundedGraph_subset {f : ℤ → ℂ} (hs : ∀ x ∉ Bias.box N, f x = 0)
    (hf : ∀ x, ‖f x‖ ≤ 1) (hN : 0 < N) (hP : 6*N < P) {τ : ℝ} (hτ : 0 < τ)
    (hfine : 6*Real.pi*N ≤ τ*P) (H : Finset ℤ) (θ : ℤ → ℝ)
    (hp : ∀ h ∈ H, τ ≤ derivPeak N f h (2*Real.pi*θ h)) :
    roundedGraph P H θ ⊆ spectrum N P f (τ/2) := by
  intro _ hm
  obtain ⟨h, hh, rfl⟩ := mem_image.mp hm
  exact (rounded_matched hN hP hs hf hτ hfine (hp h hh) (t := (θ h : UnitAddCircle)) (le_refl _)).1

/-- Matched incidence already in the original lag / circle host, not only modulo `P`.
The triangle loss is half a mesh independently of the true target. -/
theorem rounded_lifted_matched (hN : 0 < N) (hP : 6*N < P) {f : ℤ → ℂ}
    (hs : ∀ x ∉ Bias.box N, f x = 0) (hf : ∀ x, ‖f x‖ ≤ 1) {h : ℤ} {θ w τ : ℝ}
    (hτ : 0 < τ) (hfine : 6*Real.pi*N ≤ τ*P) (hp : τ ≤ derivPeak N f h (2*Real.pi*θ))
    {t : UnitAddCircle} (ht : ‖(θ : UnitAddCircle) - t‖ ≤ w) :
    (h, ZMod.toAddCircle (rounded P θ)) ∈ liftSet (spectrum N P f (τ/2)) ∧
    ‖ZMod.toAddCircle (rounded P θ) - t‖ ≤ w + 1/(2*(P:ℝ)) := by
  obtain ⟨hm, hw⟩ := rounded_matched hN hP hs hf hτ hfine hp ht
  exact ⟨(mem_liftSet_iff (lag_mem_of_peak hs hτ hp) (by omega)).mpr ⟨_,hm,rfl⟩, hw⟩

/-- Every selected node, including in a strict BSG subpiece, is a peak of the original
integer word at exactly its own frequency. This version exhibits the standard grid index. -/
theorem lifted_node {S : Finset (Node P)} {τ : ℝ} {f : ℤ → ℂ} (hS : S ⊆ spectrum N P f τ)
    (hN : 0 < N) (hP : 6*N < P) (hs : ∀ x ∉ Bias.box N, f x = 0)
    {h : ℤ} {u : UnitAddCircle} (hm : (h,u) ∈ liftSet S) :
    ∃ k : ZMod P, ((h : ZMod P), k) ∈ S ∧ ZMod.toAddCircle k = u ∧
      τ ≤ derivPeak N f h (2*Real.pi*turn k) := by
  obtain ⟨⟨l,k⟩, hlk, he⟩ := mem_map.mp hm
  have hh : l.valMinAbs = h := congrArg Prod.fst he
  have hcast : (h : ZMod P) = l := hh ▸ l.coe_valMinAbs
  have hbox : h ∈ Bias.box (2*N) := hh ▸ (mem_spectrum.mp (hS hlk)).1
  refine ⟨k, hcast.symm ▸ hlk, congrArg Prod.snd he, ?_⟩
  exact (mem_spectrum_iff hs hP hN hbox (coe_turn k)).mp (hcast.symm ▸ hS hlk)

/-- No specific choice of real lift is required to recover the true peak. -/
theorem derivPeak_of_mem_lift {S : Finset (Node P)} {τ : ℝ} {f : ℤ → ℂ}
    (hS : S ⊆ spectrum N P f τ) (hN : 0 < N) (hP : 6*N < P) (hs : ∀ x ∉ Bias.box N, f x = 0)
    {h : ℤ} {u : ℝ} (hm : (h,(u : UnitAddCircle)) ∈ liftSet S) :
    τ ≤ derivPeak N f h (2*Real.pi*u) := by
  obtain ⟨k, _, he, hp⟩ := lifted_node hS hN hP hs hm
  simpa only [derivPeak, derivSum_congr_turns N f h ((coe_turn k).trans he)] using hp

/-- Prepare the two premises of `Bias.exists_quadPeak_of_tube_mod_one`, without invoking
or re-proving it. In particular the witnesses on the lags still belong to `S`. -/
theorem tube_peak_input {S : Finset (Node P)} {τ : ℝ} {f : ℤ → ℂ} (hS : S ⊆ spectrum N P f τ)
    (hN : 0 < N) (hP : 6*N < P) (hs : ∀ x ∉ Bias.box N, f x = 0) (H : Finset ℤ) (s c w : ℝ)
    (ht : ∀ h ∈ H, ∃ u : UnitAddCircle, (h,u) ∈ liftSet S ∧
      ‖u - ((s*h+c : ℝ) : UnitAddCircle)‖ ≤ w) :
    ∃ k : ℤ → ZMod P, (∀ h ∈ H, ((h : ZMod P), k h) ∈ S) ∧
      (∀ h ∈ H, ‖((turn (k h) - (s*h+c) : ℝ) : UnitAddCircle)‖ ≤ w) ∧
      (∀ h ∈ H, τ ≤ derivPeak N f h (2*Real.pi*turn (k h))) := by
  have hx : ∀ h ∈ H, ∃ k : ZMod P, ((h : ZMod P),k) ∈ S ∧
      ‖((turn k - (s*h+c) : ℝ) : UnitAddCircle)‖ ≤ w ∧ τ ≤ derivPeak N f h (2*Real.pi*turn k) := by
    intro h hh
    obtain ⟨u, hu, hw⟩ := ht h hh
    obtain ⟨k, hk, he, hp⟩ := lifted_node hS hN hP hs hu
    exact ⟨k, hk, by rwa [AddCircle.coe_sub, coe_turn, he], hp⟩
  choose! k hk hw hp using hx
  exact ⟨k,hk,hw,hp⟩

end
end Erdos773.PeakGrid
