import Submission.R970.BoxVertex12
import Submission.R970.BoxPair12

/-! # Physical completion of an entire marked prefix
The seed hypotheses concern only a source prefix, never a resampled path.
-/
namespace MarkedBox12
open Finset Real Forced12 PhysicalRosser Erdos970.Rosser
open scoped Classical
noncomputable section

structure Config where
  s : ℕ
  D : ℕ
  X : ℝ
  η : ℝ
  lo : ℝ
  hi : ℝ
  hD : 0<D
  hX : 0<X
  hη : 0<η
  slack : (((s+1 : ℕ):ℝ)+2)*η < log 2
  spread : (18/10)*exp (((s+1 : ℕ):ℝ)*η) < 2

namespace Config
variable (C : Config)
def Y₀ := log ((C.D:ℝ)/(4*C.X))
def reader := tag C.s C.η C.lo C.hi
def own (v : List ℕ) := slice C.s (first C.s C.η C.lo C.hi (ids C.η v)) v
def terms (T : Tag) := interval (T.R C.η C.X)
def parents (T : Tag) := ((C.terms T) ×ˢ (grid C.η T.axes)).image (fun l => T.parent l.1 l.2)
def tags (S : Finset (List ℕ)) := S.image C.reader
def family (S : Finset (List ℕ)) := (C.tags S).biUnion C.parents
/-- This input is placed AFTER steering. The last bound uses only the original actual
word and the UNROUNDED radial scale `X/v.prod`, not the output boxes. -/
structure Seed (v : List ℕ) : Prop where
  prime : ∀p∈v, p.Prime
  sorted : v.Pairwise (· < ·)
  even : Even v.length
  pass : Asc C.Y₀ v
  mark : ∃k, At C.s C.η C.lo C.hi (ids C.η v) k
  small : ∀p∈v, (p:ℝ)<(11/10)*(C.X/v.prod)

lemma rebuild (v : List ℕ) : (C.reader v).lower (C.own v)=v := cutTag_parts ..
lemma Seed.shape {v} (h : C.Seed v) : Shape C.s C.η C.lo C.hi (ids C.η (C.reader v).pre) (C.reader v).axes (ids C.η (C.reader v).post) := tag_shape h.mark
lemma Seed.own_mem {v} (h : C.Seed v) : C.own v∈grid C.η (C.reader v).axes := by
  apply (mem_grid C.hη).mpr; refine ⟨?_,rfl⟩; intro p hp
  apply h.prime; rw [← C.rebuild v]; exact List.mem_append_right _ (List.mem_append_left _ hp)
lemma Seed.frozen {v} (_h : C.Seed v) {p} (hp : p∈(C.reader v).pre ∨ p∈(C.reader v).post) : p∈v := by
  rw [← C.rebuild v]; rcases hp with hp|hp
  · exact List.mem_append_left _ hp
  · exact List.mem_append_right _ (List.mem_append_right _ hp)
lemma Seed.primes {v} (h : C.Seed v) {u} (hu : u∈grid C.η (C.reader v).axes) : ∀p∈(C.reader v).lower u, p.Prime := by
  intro p hp; rcases List.mem_append.mp hp with hp|hp
  · exact h.prime _ (h.frozen C (.inl hp))
  · rcases List.mem_append.mp hp with hp|hp
    · exact ((mem_grid C.hη).mp hu).1 _ hp
    · exact h.prime _ (h.frozen C (.inr hp))
lemma Seed.order {v} (h : C.Seed v) {u} (hu : u∈grid C.η (C.reader v).axes) : ((C.reader v).lower u).Pairwise (· < ·) :=
  (C.reader v).order C.hη (h.shape C) (show ((C.reader v).lower (C.own v)).Pairwise (· < ·) by rw [C.rebuild]; exact h.sorted)
    (fun p hp => h.prime _ (h.frozen C (.inr hp))) hu

/-- Uniform radius enclosure for steering certificates: the old prefix may be any member
of its eventual tag, not a special/minimal representative. -/
theorem Seed.radius {v} (h : C.Seed v) : C.X/(v.prod:ℝ) ≤ (C.reader v).R C.η C.X ∧
    (C.reader v).R C.η C.X ≤ (C.X/v.prod)*exp (((C.s+1 : ℕ):ℝ)*C.η) := by
  let T := C.reader v
  have hh := T.range C.hη (h.own_mem C) (h.primes C (h.own_mem C))
  change T.Tmin C.η ≤ ((T.lower (C.own v)).prod:ℝ) ∧ _ at hh
  have e : T.lower (C.own v)=v := C.rebuild v
  have en : T.axes.length=C.s+1 := (h.shape C).size
  rw [e,en] at hh
  have hpos : (0:ℝ) < v.prod := Nat.cast_pos.mpr (List.prod_pos fun p hp => (h.prime p hp).pos)
  have ht : 0 < T.Tmin C.η := exp_pos _
  constructor
  · exact div_le_div_of_nonneg_left C.hX.le ht hh.1
  · change C.X/T.Tmin C.η ≤ _
    rw [div_mul_eq_mul_div,(div_le_div_iff₀ ht hpos)]
    calc C.X*v.prod ≤ C.X*(T.Tmin C.η*exp (((C.s+1:ℕ):ℝ)*C.η)) := mul_le_mul_of_nonneg_left hh.2 C.hX.le
         _ = _ := by ring

lemma Seed.lt_term {v} (h : C.Seed v) {P} (hP : P∈C.terms (C.reader v)) : ∀p∈v, p<P := by
  have hp := ((mem_interval ((C.reader v).R_pos C.η C.hX)).mp hP).2.1
  intro p hh; exact_mod_cast ((h.small _ hh).trans_le ((mul_le_mul_of_nonneg_left (h.radius C).1 (by norm_num)).trans hp) : (p:ℝ)<P)

lemma Seed.order_full {v} (h : C.Seed v) {u} (hu : u∈grid C.η (C.reader v).axes)
    {P} (hP : P∈C.terms (C.reader v)) : ((C.reader v).lower u++[P]).Pairwise (· < ·) := by
  have hs := h.order C hu
  let T := C.reader v
  have hpost : ∃ q, q∈T.post := by
    obtain ⟨_,_,_,_,_,g,q,t,he,_,_⟩ := (h.shape C).geometry
    cases hc : T.post with
    | nil => change ids C.η T.post=_ at he; simp [hc,ids] at he
    | cons p post => exact ⟨p,by simp⟩
  obtain ⟨q,hq⟩ := hpost
  have hl : ∀ p∈T.lower u, p<P := by
    intro p hp; rcases List.mem_append.mp hp with h1|h2
    · exact h.lt_term C hP p (h.frozen C (.inl h1))
    · rcases List.mem_append.mp h2 with h2|h3
      · exact ((List.pairwise_append.mp (List.pairwise_append.mp hs).2.1).2.2 _ h2 _ hq).trans (h.lt_term C hP q (h.frozen C (.inr hq)))
      · exact h.lt_term C hP p (h.frozen C (.inr h3))
  exact List.pairwise_append.mpr ⟨hs,by simp,fun p hp q hq => (List.mem_singleton.mp hq) ▸ hl p hp⟩

lemma Seed.full_primes {v} (h : C.Seed v) {u} (hu : u∈grid C.η (C.reader v).axes)
    {P} (hP : P∈C.terms (C.reader v)) : ∀p∈(C.reader v).lower u++[P], p.Prime := by
  simp only [List.forall_mem_append,List.forall_mem_singleton]
  exact ⟨h.primes C hu,((mem_interval ((C.reader v).R_pos C.η C.hX)).mp hP).1⟩

lemma Seed.change {v} (h : C.Seed v) {u} (hu : u∈grid C.η (C.reader v).axes) :
    Drift C.η (C.s+1) v ((C.reader v).lower u) := by
  let T := C.reader v
  have hd := (((grid_drift C.hη (h.own_mem C) hu).back T.post).front T.pre)
  change Drift C.η T.axes.length (T.lower (C.own v)) (T.lower u) at hd
  simpa only [T,(h.shape C).size,C.rebuild] using hd

theorem Seed.dyad {v} (h : C.Seed v) {u} (hu : u∈grid C.η (C.reader v).axes) {P} (hP : P∈C.terms (C.reader v)) :
    (11/10)*C.X ≤ ((C.reader v).parent P u:ℝ) ∧ ((C.reader v).parent P u:ℝ)<2*C.X :=
  (C.reader v).dyad C.hη C.hX hu (h.primes C hu) (by rw [(h.shape C).size]; exact C.spread) hP

/-- All new vertices pass STRICTLY; even the `≤` convention of `cubeCut` is not needed.
Parity is that of the total number of prime factors, not the parity of the integer product. -/
theorem Seed.physical {v} (h : C.Seed v) {u} (hu : u∈grid C.η (C.reader v).axes) {P} (hP : P∈C.terms (C.reader v)) :
    let l := (C.reader v).lower u ++ [P]
    Odd l.length ∧ ∀ (a : List ℕ) (p : ℕ) (t : List ℕ), l.reverse=a++p::t → Even (a.length+1) → (a.prod:ℝ)*(p:ℝ)^3 < C.D := by
  let l := (C.reader v).lower u ++ [P]
  have hd := h.change C hu
  have hev := hd.length_eq ▸ h.even
  have ho : Odd l.length := by
    simp only [l,List.length_append,List.length_singleton]; rw [Nat.even_iff] at hev; rw [Nat.odd_iff]; omega
  have hp := h.full_primes C hu hP
  have hs := (hd.asc C.hη.le h.pass).terminal hev P
  refine ⟨ho,strict_tests (Nat.cast_pos.mpr C.hD) (fun p hmem => (hp p hmem).pos) ho hs ?_⟩
  apply dyadic_slack (Nat.cast_pos.mpr C.hD) C.hX (fun p hmem => (hp p hmem).pos) _ C.slack
  rw [(C.reader v).prod_word]; exact (h.dyad C hu hP).2.le

lemma Seed.legal {v} (h : C.Seed v) {u} (hu : u∈grid C.η (C.reader v).axes) {P} (hP : P∈C.terms (C.reader v)) :
    Legal (C.D:ℝ) ((C.reader v).lower u++[P]).reverse := fun a p t he hpar => ((h.physical C hu hP).2 a p t he hpar).le

/-- Actual integer Rosser recursion on ALL primes below `z`. Since `P` is the
largest vertex, its upper cap alone suffices for pool membership. -/
theorem Seed.in_moduli {v} (h : C.Seed v) {u} (hu : u∈grid C.η (C.reader v).axes) {P} (hP : P∈C.terms (C.reader v))
    {z : ℕ} (hz : P<z) : (C.reader v).parent P u ∈ moduli (cubeCut C.D) (primesDescending z) 1 false := by
  let T := C.reader v
  let l := T.lower u++[P]
  have hs := h.order_full C hu hP
  have hr : l.reverse.Pairwise (· > ·) := List.pairwise_reverse.mpr hs
  have hpool : l.reverse ⊆ primesDescending z := by
    intro p hp; have hmem := List.mem_reverse.mp hp
    apply (Finset.mem_sort _).mpr; apply Nat.mem_primesBelow.mpr
    refine ⟨?_,h.full_primes C hu hP p hmem⟩
    rcases List.mem_append.mp hmem with hl|he
    · exact ((List.pairwise_append.mp hs).2.2 _ hl P (by simp)).trans hz
    · exact (List.mem_singleton.mp he) ▸ hz
  have hsub := List.sublist_of_subperm_of_pairwise (List.subperm_of_subset hr.nodup hpool) hr (primeSegment_primesDescending z).descending
  have hd := mem_cubeCut_of_legal hsub (h.legal C hu hP)
  simpa only [l,List.prod_reverse,T,Tag.prod_word] using hd

end Config
end
end MarkedBox12
