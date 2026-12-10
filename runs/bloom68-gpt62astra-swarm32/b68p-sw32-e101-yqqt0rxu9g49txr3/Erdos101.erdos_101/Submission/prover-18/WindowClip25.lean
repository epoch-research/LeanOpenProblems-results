import Submission.WindowGeom25
import Submission.Research.ProjectiveFlex.ModelResidual
import Mathlib.Tactic

/-! # A two-clock restriction of infinitesimal motions on true fourfold events

The geometric window may be clipped by an arbitrary finite set of bad labels.
A bad label can spoil at most one event of a given center, even if the same
bad label is used many times in the whole geometry. The two inward sibling
labels at all surviving events interpolate the evaluated center velocity.
An L¹ bound on the partners plus two separated clocks therefore gives a
pointwise bound on both coordinates. There is no independent-row assumption.
-/

namespace Erdos101.WindowClip25

open Erdos101.WindowGeom25
open Erdos101.ModelResidual

variable {I E : Type*} (G : Geometry I E)

/-- Pair uniqueness in the true event roster. This only concerns named events. -/
def PairUnique := ∀ ⦃i j : I⦄, i ≠ j → ∀ ⦃e f : E⦄,
  G.Incident i e → G.Incident j e → G.Incident i f → G.Incident j f → e = f

abbrev Sib₁ (i : I) (e : E) := G.lab e (other₁ (G.slot i))
abbrev Sib₂ (i : I) (e : E) := G.lab e (other₂ (G.slot i))

/-- The actual event list may always be localized to a finite list at this point. -/
structure Window (i : I) (lo hi : ℝ) where
  events : Finset E
  true_event : ∀ e ∈ events, G.Incident i e
  time_mem : ∀ e ∈ events, G.signedTime i e ∈ Set.Icc lo hi

namespace Window

variable {G} {i : I} {lo hi : ℝ} (W : Window G i lo hi)

noncomputable def kept (S : Finset I) : Finset E := by
  classical exact W.events.filter (fun e => Sib₁ G i e ∈ S ∧ Sib₂ G i e ∈ S)

@[simp] theorem mem_kept {S : Finset I} {e : E} : e ∈ W.kept S ↔
    e ∈ W.events ∧ Sib₁ G i e ∈ S ∧ Sib₂ G i e ∈ S := by
  classical simp [kept]

theorem card_le_kept_add {T S : Finset I} [DecidableEq I] (hu : PairUnique G)
    (ht : ∀ e ∈ W.events, Sib₁ G i e ∈ T ∧ Sib₂ G i e ∈ T) :
    W.events.card ≤ (W.kept S).card + (T \ S).card := by
  classical
  let D := W.events \ W.kept S
  let bad (e : E) : I := if Sib₁ G i e ∈ S then Sib₂ G i e else Sib₁ G i e
  have hbad {e : E} (he : e ∈ D) : bad e ∈ T \ S := by
    obtain ⟨he, hn⟩ := Finset.mem_sdiff.mp he
    obtain ⟨h1,h2⟩ := ht e he
    rw [mem_kept] at hn
    by_cases h : Sib₁ G i e ∈ S
    · simp only [bad,if_pos h,Finset.mem_sdiff]; exact ⟨h2, fun h' => hn ⟨he,h,h'⟩⟩
    · simp only [bad,if_neg h,Finset.mem_sdiff]; exact ⟨h1,h⟩
  have hh (e : E) : bad e ≠ i ∧ G.Incident (bad e) e := by
    obtain ⟨hne1,hne2,_⟩ := other_labels_distinct G i e
    dsimp [bad]; split
    · exact ⟨hne2,(incident_iff_exists G _ e).2 ⟨_,rfl⟩⟩
    · exact ⟨hne1,(incident_iff_exists G _ e).2 ⟨_,rfl⟩⟩
  have hinj : Set.InjOn bad (↑D : Set E) := by
    intro e he f hf h
    apply hu (hh e).1
    · exact (hh e).2
    · exact W.true_event e (Finset.mem_sdiff.mp he).1
    · rw [h]; exact (hh f).2
    · exact W.true_event f (Finset.mem_sdiff.mp hf).1
  have hd := Finset.card_le_card_of_injOn bad (fun _ h => hbad h) hinj
  have hk : W.kept S ⊆ W.events := fun _ h => (mem_kept W).1 h |>.1
  have hd' : D.card + (W.kept S).card = W.events.card := Finset.card_sdiff_add_card_eq_card hk
  omega

/-- A sibling in a prescribed different slot is never reused across a center's
kept clock. In particular there is a clock with inexpensive partners for any
nonnegative unary expense on the retained label roster. -/
theorem sum_cost_le {S : Finset I} (hu : PairUnique G) (h : I → ℝ)
    (h0 : ∀ j ∈ S, 0 ≤ h j) :
    (∑ e ∈ W.kept S, (h (Sib₁ G i e) + h (Sib₂ G i e))) ≤ 2 * ∑ j ∈ S, h j := by
  classical
  have summ (q : Fin 4) (hne : q ≠ G.slot i)
      (hmem : ∀ e ∈ W.kept S, G.lab e q ∈ S) :
      ∑ e ∈ W.kept S, h (G.lab e q) ≤ ∑ j ∈ S, h j := by
    have hinj : Set.InjOn (fun e => G.lab e q) (↑(W.kept S) : Set E) := by
      intro e he f hf heq
      have hne' : G.lab e q ≠ i := fun hn => hne (by simpa [G.slot_lab] using congrArg G.slot hn)
      apply hu hne'
      · exact (incident_iff_exists G _ _).2 ⟨q,rfl⟩
      · exact W.true_event _ ((mem_kept W).1 he).1
      · change G.lab e q = G.lab f q at heq
        rw [heq]; exact (incident_iff_exists G _ _).2 ⟨q,rfl⟩
      · exact W.true_event _ ((mem_kept W).1 hf).1
    rw [←Finset.sum_image hinj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hmem) (fun j hj _ => h0 j hj)
  rw [Finset.sum_add_distrib,two_mul]
  apply add_le_add
  · exact summ _ (other_slots _).2.2.1 (fun e he => ((mem_kept W).1 he).2.1)
  · exact summ _ (other_slots _).2.2.2.1 (fun e he => ((mem_kept W).1 he).2.2)

end Window

private theorem abs_energy (x : ℝ) : |x| ≤ x^2+1 := by
  nlinarith [sq_nonneg (|x|-1),sq_abs x,abs_nonneg x]

def weight (w : I → ℝ × ℝ) (i : I) := |(w i).1| + |(w i).2|

theorem total_weight {S : Finset I} {R C : ℝ} (w : I → ℝ × ℝ)
    (hen : ∑ j ∈ S, ((w j).1^2 + (w j).2^2) ≤ R) (hcard : (S.card:ℝ) ≤ C*R) :
    ∑ j ∈ S, weight w j ≤ (1+2*C)*R := calc
  _ ≤ ∑ j ∈ S, (((w j).1^2 + (w j).2^2) + 2) := Finset.sum_le_sum fun j _ => by
    dsimp [weight]; linarith only [abs_energy (w j).1, abs_energy (w j).2]
  _ ≤ _ := by rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]; linarith only [hen,hcard]

theorem Window.exists_light {i : I} {lo hi : ℝ} (W : Window G i lo hi) {ρ R C : ℝ} {S : Finset I}
    (hu : PairUnique G) {w : I → ℝ × ℝ}
    (hρ : 0 < ρ) (hR : 0 < R) (hC : 0 ≤ C) (hsize : ρ*R ≤ ((W.kept S).card:ℝ))
    (hweight : ∑ j ∈ S, weight w j ≤ (1+2*C)*R) :
    ∃ e ∈ W.kept S, weight w (Sib₁ G i e) + weight w (Sib₂ G i e) ≤ 2*(1+2*C)/ρ := by
  classical
  have hpos : 0 < ((W.kept S).card:ℝ) := (mul_pos hρ hR).trans_le hsize
  have hne : (W.kept S).Nonempty := Finset.card_pos.mp (by exact_mod_cast hpos)
  apply Finset.exists_le_of_sum_le (g := fun _ => 2*(1+2*C)/ρ) hne
  rw [Finset.sum_const,nsmul_eq_mul]
  refine (W.sum_cost_le (S := S) hu (weight w) (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _))).trans ?_
  calc
    _ ≤ 2 * ((1+2*C)*R) := by linarith
    _ = ρ * R * (2*(1+2*C)/ρ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right hsize (by positivity)

/-- Velocities have already been rescaled in the offset coordinate. All labels
in `S` on a named edge admit a common affine-in-slope evaluation. A missing
fourth label therefore does not destroy the other triple's constraint. -/
def ScaledFlex (S : Finset I) (R : ℝ) (w : I → ℝ × ℝ) := ∀ e,
  ∃ A B : ℝ, ∀ q : Fin 4, G.lab e q ∈ S →
    G.time e / R * (w (G.lab e q)).1 + (w (G.lab e q)).2 = A + B * G.m (G.lab e q)

private theorem abs_spread {Δ U : ℝ} (gap : G.Gap Δ) (spread : G.Spread U) (hΔ : 0 ≤ Δ)
    {i j : I} (hne : G.slot i ≠ G.slot j) : |G.m i - G.m j| ≤ U := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm,abs_of_nonneg (hΔ.trans (gap h))]; apply spread h
  · rw [abs_of_nonneg (hΔ.trans (gap h))]; apply spread h

private theorem interpolate {xi xj xk yi yj yk A B Δ U : ℝ}
    (hc : yi = A+B*xi) (hj : yj = A+B*xj) (hk : yk = A+B*xk)
    (hg : Δ ≤ |xk-xj|) (hu : |xk-xi| ≤ U) (hu' : |xi-xj| ≤ U) :
    Δ * |yi| ≤ U*(|yj|+|yk|) := calc
  _ ≤ |xk-xj| *|yi| := mul_le_mul_of_nonneg_right hg (abs_nonneg _)
  _ = |(xk-xi)*yj + (xi-xj)*yk| := by rw [←abs_mul,hc,hj,hk]; congr 1; ring
  _ ≤ |(xk-xi)*yj| + |(xi-xj)*yk| := abs_add_le _ _
  _ ≤ _ := by
    rw [abs_mul,abs_mul,mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right hu (abs_nonneg _)) (mul_le_mul_of_nonneg_right hu' (abs_nonneg _))

private theorem eval_point {x u v T : ℝ} (h : |x| ≤ T) :
    |x*u+v| ≤ (1+T)*(|u|+|v|) := calc
  _ ≤ |x*u|+|v| := abs_add_le _ _
  _ ≤ T*|u|+|v| := by rw [abs_mul]; gcongr
  _ ≤ _ := by nlinarith only [abs_nonneg u,mul_nonneg ((abs_nonneg _).trans h) (abs_nonneg v)]

/-- The separated opposite slots interpolate the center at the true event time. -/
theorem interpolate_siblings {S : Finset I} {R Δ U T : ℝ} {w : I → ℝ × ℝ}
    (hflex : ScaledFlex G S R w) (hΔ : 0 < Δ) (hU : 0 ≤ U) (gap : G.Gap Δ) (spread : G.Spread U)
    {i : I} {e : E} (hi : i ∈ S) (he : G.Incident i e) (hj : Sib₁ G i e ∈ S) (hk : Sib₂ G i e ∈ S)
    (ht : |G.time e / R| ≤ T) :
    Δ * |G.time e/R*(w i).1+(w i).2| ≤ U*(1+T)*(weight w (Sib₁ G i e) + weight w (Sib₂ G i e)) := by
  obtain ⟨a,b,h⟩ := hflex e
  have hi' := h (G.slot i)
  rw [show G.lab e (G.slot i) = i from he] at hi'
  have hlt : G.slot (Sib₁ G i e) < G.slot (Sib₂ G i e) := by
    simp only [Sib₁,Sib₂,G.slot_lab]
    have aux : ∀ s : Fin 4, other₁ s < other₂ s := by decide
    exact aux _
  obtain ⟨_,_,hn1,hn2,_⟩ := other_slots (G.slot i)
  have hki : G.slot (Sib₂ G i e) ≠ G.slot i := by simpa only [Sib₂,G.slot_lab] using hn2
  have hij : G.slot i ≠ G.slot (Sib₁ G i e) := by simpa only [Sib₁,G.slot_lab] using Ne.symm hn1
  have it := interpolate (hi' hi) (h _ hj) (h _ hk) ((gap hlt).trans (le_abs_self _))
    (abs_spread G gap spread hΔ.le hki) (abs_spread G gap spread hΔ.le hij)
  refine it.trans ?_
  rw [mul_assoc,mul_add (1+T)]
  exact mul_le_mul_of_nonneg_left (add_le_add (eval_point ht) (eval_point ht)) hU

/-- Reconstruct two scalar coordinates from two bounded time evaluations. -/
theorem two_clocks {s t u v a T K : ℝ} (ha : 0 < a) (hst : a ≤ |s-t|)
    (hs : |s| ≤ T) (hk : |s*u+v| ≤ K) (hk' : |t*u+v| ≤ K) :
    |u| + |v| ≤ K + (T+1)*(2*K/a) := by
  have hu : |u| ≤ 2*K/a := by
    apply (le_div_iff₀ ha).2
    calc
      _ ≤ |s-t| *|u| := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right hst (abs_nonneg _)
      _ = |(s*u+v) - (t*u+v)| := by rw [←abs_mul]; congr 1; ring
      _ ≤ |s*u+v| + |t*u+v| := abs_sub _ _
      _ ≤ _ := by linarith
  have hv : |v| ≤ K + T*|u| := calc
    _ = |(s*u+v) - s*u| := by ring_nf
    _ ≤ |s*u+v|+|s*u| := abs_sub _ _
    _ ≤ _ := by rw [abs_mul]; gcongr
  calc
    _ ≤ K+(T+1)*|u| := by linarith only [hv]
    _ ≤ _ := by have hT := (abs_nonneg s).trans hs; gcongr

/-- Constants depend only on count, angle and interval parameters, not on a
window size `R`, particular event times, or the bad roster. -/
noncomputable def hitBound (a Δ U C ρ : ℝ) := U * (1+4*a) * (2*(1+2*C)/ρ) / Δ
noncomputable def coordBound (a Δ U C ρ : ℝ) := hitBound a Δ U C ρ + (4*a+1)*(2*hitBound a Δ U C ρ/a)

/-- End-to-end deterministic two-clock estimate: rate lower bounds BEFORE
removing bad labels are sufficient. Each provided event comes from the true
clock of the center; no preselected interpolation rows on the clipped set. -/
theorem coordinate_bound {S D : Finset I} [DecidableEq I] {a Δ U C ρ R : ℝ}
    (hR : 0 < R) (ha : 0 < a) (hΔ : 0 < Δ) (hU : 0 ≤ U) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hsmall : 4*a*U ≤ 1) (gap : G.Gap Δ) (spread : G.Spread U) (hu : PairUnique G)
    (hD : ∀ j, |G.b j| ≤ R ↔ j ∈ D) (hS : S ⊆ D)
    (hcard : (S.card:ℝ) ≤ C*R) (hbad : ((D \ S).card:ℝ) ≤ ρ*R)
    (hclocks : ∀ i ∈ S, ∃ W : Window G i (a*R) (2*a*R), ∃ X : Window G i (3*a*R) (4*a*R),
      2*ρ*R ≤ (W.events.card:ℝ) ∧ 2*ρ*R ≤ (X.events.card:ℝ))
    {w : I → ℝ × ℝ} (hf : ScaledFlex G S R w) (hen : ∑ j ∈ S, ((w j).1^2+(w j).2^2) ≤ R) :
    ∀ i ∈ S, weight w i ≤ coordBound a Δ U C ρ := by
  classical
  have hweight := total_weight w hen hcard
  intro i hi
  obtain ⟨W,X,hl,hh⟩ := hclocks i hi
  have hbin := (hD i).2 (hS hi)
  have light {l h : ℝ} (Y : Window G i l h) (ll : a*R ≤ l) (lu : h ≤ 4*a*R)
      (hsz : 2*ρ*R ≤ (Y.events.card:ℝ)) : ∃ e ∈ Y.events,
      |G.time e/R| ≤ 4*a ∧ |G.time e/R*(w i).1+(w i).2| ≤ hitBound a Δ U C ρ := by
    have hsibs {e} (he : e ∈ Y.events) : G.SiblingsInStrip i e R :=
      siblings_in_strip G gap spread hΔ.le hR ha hsmall hbin (Y.true_event _ he)
        ⟨ll.trans (Y.time_mem _ he).1, (Y.time_mem _ he).2.trans lu⟩
    have hclip := Y.card_le_kept_add (T:=D) (S:=S) hu (fun _ he => ⟨(hD _).1 (hsibs he).1,(hD _).1 (hsibs he).2⟩)
    have hclip' : (Y.events.card:ℝ) ≤ ((Y.kept S).card:ℝ) + ((D\S).card:ℝ) := by exact_mod_cast hclip
    have hz : ρ*R ≤ ((Y.kept S).card:ℝ) := by linarith only [hsz,hclip',hbad]
    obtain ⟨e,he,hs⟩ := Y.exists_light G hu hρ hR hC hz hweight
    obtain ⟨hem,hj,hk⟩ := (Y.mem_kept).1 he
    have ht := (normalized_time G hR ha.le (e := e) (i := i)
      (show _ ∈ Set.Icc (a*R) ((4*a)*R) from ⟨ll.trans (Y.time_mem _ hem).1,(Y.time_mem _ hem).2.trans lu⟩)).2
    refine ⟨e,hem,ht,(le_div_iff₀ hΔ).2 ?_⟩
    rw [mul_comm]
    exact (interpolate_siblings G hf hΔ hU gap spread hi (Y.true_event _ hem) hj hk ht).trans
      (mul_le_mul_of_nonneg_left hs (by positivity))
  obtain ⟨e,he,hte,heval⟩ := light W le_rfl (by linarith only [mul_pos ha hR]) hl
  obtain ⟨f,hf',_,hfeval⟩ := light X (by linarith only [mul_pos ha hR]) le_rfl hh
  exact two_clocks ha (normalized_gap G hR ha (W.time_mem _ he) (X.time_mem _ hf')).1 hte heval hfeval

/-- Distinct physical event positions give pair uniqueness, even without an
assumption about all other unmarked intersections in a limit geometry. -/
theorem pairUnique_of_position {Δ : ℝ} (hΔ : 0 < Δ) (gap : G.Gap Δ)
    (hpos : Function.Injective fun e => (G.time e,G.y e)) : PairUnique G := by
  intro i j hne e f hie hje hif hjf
  have hs : G.slot i ≠ G.slot j := by
    intro hequal
    apply hne
    calc i = G.lab e (G.slot i) := hie.symm
         _ = G.lab e (G.slot j) := congrArg (G.lab e) hequal
         _ = j := hje
  have hm : G.m i ≠ G.m j := by
    intro heq; rcases lt_or_gt_of_ne hs with h | h <;> linarith only [hΔ,gap h,heq]
  have hcon {k : I} {a : E} (h : G.Incident k a) : G.b k + G.m k*G.time a = G.y a := by
    simpa only [show G.lab a (G.slot k) = k from h] using G.meet a (G.slot k)
  have ht : G.time e = G.time f := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (G.m i-G.m j)*(G.time e-G.time f) = 0 by
      linear_combination hcon hie - hcon hif - hcon hje + hcon hjf)).resolve_left (sub_ne_zero.mpr hm)
  apply hpos; apply Prod.ext ht
  linarith only [hcon hie,hcon hif,congrArg (G.m i * ·) ht]

/-- Unrestricted projective tangent equations in the original physical chart. -/
def Flex (v : I → ℝ × ℝ) := ∀ e, ∃ A B : ℝ, ∀ j,
  G.time e*(v (G.lab e j)).1+(v (G.lab e j)).2 = A+B*G.m (G.lab e j)

noncomputable def extendArray (S : Finset I) (z : S → ℝ × ℝ) (i : I) : ℝ × ℝ :=
  open Classical in if h : i ∈ S then z ⟨i,h⟩ else 0

@[simp] theorem extend_mem {S : Finset I} (z : S → ℝ × ℝ) (i : I) (h : i ∈ S) :
    extendArray S z i = z ⟨i,h⟩ := dif_pos h

@[simp] theorem extend_notMem {S : Finset I} (z : S → ℝ × ℝ) (i : I) (h : i ∉ S) :
    extendArray S z i = 0 := dif_neg h

/-- The finite least-squares projection is a restriction of a global linear
combination of full tangents, not an arbitrary patch-specific interpolation. -/
theorem scaledFlex_of_correction {P : Type*} [AddCommGroup P] [Module ℝ P]
    {M : P →ₗ[ℝ] (I → ℝ × ℝ)} {w : I → ℝ × ℝ} {S : Finset I} {R : ℝ}
    {z : S → ℝ × ℝ} (H : ArraySpec M w S R z) (hw : Flex G w) (hm : ∀ p, Flex G (M p)) :
    ScaledFlex G S R (extendArray S z) := by
  obtain ⟨c,_,a,ha⟩ := H.correction_apply
  intro e
  obtain ⟨A,B,h⟩ := hw e
  obtain ⟨A',B',h'⟩ := hm a e
  refine ⟨(c/R)*(A-A'),(c/R)*(B-B'),?_⟩
  intro j hj
  rw [extend_mem _ _ hj,ha ⟨G.lab e j,hj⟩]
  dsimp only [Subtype.coe_mk,Prod.fst,Prod.snd]
  linear_combination (c/R)*(h j - h' j)

theorem extend_energy {P : Type*} [AddCommGroup P] [Module ℝ P]
    {M : P →ₗ[ℝ] (I → ℝ × ℝ)} {w : I → ℝ × ℝ} {S : Finset I} {R : ℝ}
    {z : S → ℝ × ℝ} (H : ArraySpec M w S R z) :
    (∑ j ∈ S, ((extendArray S z j).1^2+(extendArray S z j).2^2)) = R := by
  rw [←Finset.sum_coe_sort]
  simpa only [extend_mem _ _ (Subtype.coe_prop _)] using H.energy

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Interpolation in the unscaled universal coordinate array. -/
def AffineLift (Q : I → V) : Prop := ∀ e, ∃ a b : V, ∀ j,
  Q (G.lab e j) = a + G.m (G.lab e j) • b

abbrev Params (V : Type*) [AddCommGroup V] [Module ℝ V] := Module.Dual ℝ V × Module.Dual ℝ V × Module.Dual ℝ V

/-- Full three-row model of a changing projective camera: `(L,H,N)` sends
`i` to `(L(Q_i) + m_i N(Q_i), H(Q_i) + b_i N(Q_i))`. -/
def model (Q : I → V) : Params V →ₗ[ℝ] (I → ℝ × ℝ) where
  toFun p i := (p.1 (Q i) + G.m i*p.2.2 (Q i), p.2.1 (Q i) + G.b i*p.2.2 (Q i))
  map_add' a b := by ext i <;> simp <;> ring
  map_smul' r a := by ext i <;> simp <;> ring

theorem model_flex {Q : I → V} (hf : AffineLift G Q) (p : Params V) : Flex G (model G Q p) := by
  intro e
  obtain ⟨c,d,h⟩ := hf e
  refine ⟨G.time e * p.1 c + p.2.1 c + G.y e * p.2.2 c,
    G.time e * p.1 d + p.2.1 d + G.y e * p.2.2 d,?_⟩
  intro j; simp only [model,LinearMap.coe_mk,AddHom.coe_mk,h,map_add,map_smul,smul_eq_mul]
  linear_combination (p.2.2 c+G.m (G.lab e j)*p.2.2 d)*(G.meet e j)

/-- Orthogonality survives *any* row reparametrization of the lift, including
dividing its last coordinate by R. Tests use the rescaled `b_i/R`. -/
theorem orthogonal_rechart {Q : I → V} {w : I → ℝ × ℝ} {S : Finset I} {R : ℝ} {z : S → ℝ × ℝ}
    {V' : Type*} [AddCommGroup V'] [Module ℝ V'] (H : ArraySpec (model G Q) w S R z) (hR : R ≠ 0)
    (A : V →ₗ[ℝ] V') (p : Params V') :
    (∑ j : S, ((z j).1*(p.1 (A (Q j)) + G.m j*p.2.2 (A (Q j))) +
      (z j).2*(p.2.1 (A (Q j)) + (G.b j/R)*p.2.2 (A (Q j))))) = 0 := by
  have h := H.orthogonal (p.1.comp A,R • p.2.1.comp A,p.2.2.comp A)
  convert h using 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [model,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.comp_apply,LinearMap.smul_apply,smul_eq_mul]
  field_simp

/-- Full per-scale finite incidence inputs. No global hypotheses about all
four labels staying in the slab are required. -/
structure Strip [DecidableEq I] (R a C ρ : ℝ) where
  slab : Finset I
  keep : Finset I
  in_slab : ∀ j, |G.b j| ≤ R ↔ j ∈ slab
  sub : keep ⊆ slab
  size : (keep.card:ℝ) ≤ C*R
  lost : ((slab \ keep).card:ℝ) ≤ ρ*R
  clocks : ∀ i ∈ keep, ∃ W : Window G i (a*R) (2*a*R), ∃ X : Window G i (3*a*R) (4*a*R),
    2*ρ*R ≤ (W.events.card:ℝ) ∧ 2*ρ*R ≤ (X.events.card:ℝ)

/-- Finite analytic-to-incidence interface. A single globally nonmodel
projective tangent gives a fixed obstruction roster F. On *every* good
window containing F, there is a bounded canonical residual array with
exact energy, zero model moments and affine evaluations on the retained
labels at every true event. -/
theorem bounded_residual [DecidableEq I] [FiniteDimensional ℝ V] {a Δ U C ρ : ℝ}
    {Q : I → V} {w : I → ℝ × ℝ} (hf : AffineLift G Q) (hw : Flex G w)
    (hn : w ∉ LinearMap.range (model G Q))
    (ha : 0 < a) (hΔ : 0 < Δ) (hU : 0 ≤ U) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hsmall : 4*a*U ≤ 1) (gap : G.Gap Δ) (spread : G.Spread U)
    (hpos : Function.Injective fun e => (G.time e,G.y e)) :
    ∃ F : Finset I, F.card ≤ Module.finrank ℝ (LinearMap.range (model G Q)) + 1 ∧
      ∀ R > 0, ∀ W : Strip G R a C ρ, F ⊆ W.keep →
      ∃ z : W.keep → ℝ × ℝ, ArraySpec (model G Q) w W.keep R z ∧
        ScaledFlex G W.keep R (extendArray W.keep z) ∧
        ∀ j, weight (extendArray W.keep z) j ≤ coordBound a Δ U C ρ := by
  obtain ⟨F,hFc,_,hwin⟩ := finite_normalization hn
  refine ⟨F,hFc,?_⟩
  intro R hR W hF
  have H := hwin W.keep hF R hR
  have hsc := scaledFlex_of_correction G H hw (model_flex G hf)
  have hb := coordinate_bound G hR ha hΔ hU hC hρ hsmall gap spread (pairUnique_of_position G hΔ gap hpos)
    W.in_slab W.sub W.size W.lost W.clocks hsc (extend_energy H).le
  refine ⟨_,H,hsc,?_⟩
  intro j
  by_cases hj : j ∈ W.keep
  · exact hb j hj
  · simp only [weight,extend_notMem _ _ hj,Prod.fst_zero,Prod.snd_zero,abs_zero,zero_add]
    unfold coordBound hitBound; positivity

end Erdos101.WindowClip25
