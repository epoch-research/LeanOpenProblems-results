import Submission.ReadyFamily184
import Submission.HubsChoice184
import Submission.SmoothMass184

/-! A half-budget hub supply for a partial family. The charging argument is
that for rough ribbons: it needs simplicity and edge disjointness, not a
partition of the main graph. A separate supply is allowed for the repair band. -/
namespace EG184.Readying
set_option linter.style.openClassical false
open scoped Classical
set_option exponentiation.threshold 4096
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P}

structure Supply (D : Family F) where
  via : Tri V → V
  bad : Finset (Tri V)
  few : bad.card ≤ t^500
  valid : ∀ a ∈ regularTrips D.rs, via a ∈ nb J.E J.core a.2.1
  demand : ∀ k ∈ J.keys B.H, (2*10^8 : ℝ) * (((regularTrips D.rs \ bad).filter
    (fun a => k ∈ hopKeys J B.H a (via a))).card : ℝ) ≤ J.W B.Z B.H k

namespace Charge
private abbrev spread (r : List (V × V)) := r.flatMap fun v => [v.1, v.2]

private theorem edges_step (x l z : V) (s : List V) :
    edgeListSet (x :: l :: z :: s) = insert s(x,l) (insert s(z,l) (edgeListSet (z :: s))) := by
  rw [show s(z,l) = s(l,z) from Sym2.eq_swap]
  simp [edgeListSet, lineEdges]

private theorem seq_spec (r : List (V × V)) (x : V) {a : Tri V}
    (hn : (x :: spread r).Nodup) (ha : a ∈ Ribbon.tripSeq x r) :
    a.1 ∈ x :: r.map Prod.snd ∧ a.2.2 ∈ x :: r.map Prod.snd ∧
    a.2.1 ∈ x :: spread r ∧ a.1 ≠ a.2.2 ∧
    s(a.1,a.2.1) ∈ edgeListSet (x :: spread r) ∧ s(a.2.2,a.2.1) ∈ edgeListSet (x :: spread r) := by
  induction r generalizing x with
  | nil => simp [Ribbon.tripSeq] at ha
  | cons v r ih =>
    obtain ⟨l,z⟩ := v
    change (x :: l :: z :: spread r).Nodup at hn
    change _ ∈ x :: z :: _ ∧ _ ∈ x :: z :: _ ∧ _ ∈ x :: l :: z :: spread r ∧ _ ∧
      _ ∈ edgeListSet (x :: l :: z :: spread r) ∧ _ ∈ edgeListSet (x :: l :: z :: spread r)
    rw [edges_step]
    rcases List.mem_cons.mp ha with rfl | ht
    · have hx : x ∉ l :: z :: spread r := (List.nodup_cons.mp hn).1
      exact ⟨by simp, by simp, by simp, fun he => hx (List.mem_cons_of_mem l (List.mem_cons.mpr (Or.inl he))), by simp, by simp⟩
    · obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ih z hn.of_cons.of_cons ht
      exact ⟨List.mem_cons_of_mem x h₁, List.mem_cons_of_mem x h₂,
        List.mem_cons_of_mem x (List.mem_cons_of_mem l h₃), h₄,
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h₅),
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h₆)⟩

private theorem seq_centers (r : List (V × V)) (x : V) :
    ((Ribbon.tripSeq x r).map fun a => a.2.1).Sublist (x :: spread r) := by
  induction r generalizing x with
  | nil => simp [Ribbon.tripSeq]
  | cons v r ih =>
    obtain ⟨l,z⟩ := v
    exact ((ih z).cons_cons l).cons x

private theorem witness (D : Family F) {a : Tri V} (ha : a ∈ regularTrips D.rs) :
    ∃ p ∈ D.rs, (∃ g, p.flag = some g) ∧ a ∈ p.trips := by
  obtain ⟨p,hp,hat⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ha)
  obtain ⟨hp,hg⟩ := List.mem_filter.mp hp
  exact ⟨p,hp,Option.isSome_iff_exists.mp hg,hat⟩

/-- Vertex and edge facts for later charging. Both edges are written with
an active endpoint first, regardless of the ribbon's traversal order. -/
structure TripFacts (J : Scene V t) (B : Smooth J) (P : Painted J B) (a : Tri V) : Prop where
  left : a.1 ∈ active J B.Z P.col
  right : a.2.2 ∈ active J B.Z P.col
  center : a.2.1 ∈ J.U \ B.Z
  apart : a.1 ≠ a.2.2
  first : s(a.1,a.2.1) ∈ J.E
  second : s(a.2.2,a.2.1) ∈ J.E

theorem trip_facts (D : Family F) {a : Tri V} (ha : a ∈ regularTrips D.rs) : TripFacts J B P a := by
  obtain ⟨p,hp,⟨g,hg⟩,hat⟩ := witness D ha
  have ok := D.good p hp
  obtain ⟨hl,hr,hm,hne,e₁,e₂⟩ := seq_spec p.run p.start ok.simple hat
  have sub : p.edges ⊆ J.E := fun e he => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (ok.sub he)).1).1
  exact ⟨ok.activeAnc _ hl, ok.activeAnc _ hr,
    Finset.mem_sdiff.mpr ⟨(J.onE _ _ (sub e₁)).2.1, (ok.reg g hg _ hm).1⟩, hne, sub e₁, sub e₂⟩

theorem nb_nonempty (D : Family F) {a : Tri V} (ha : a ∈ regularTrips D.rs) :
    (nb J.E J.core a.2.1).Nonempty := by
  have h := trip_facts D ha
  apply Exists.intro a.1 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp h.left).1).1, ?_⟩)
  rw [Sym2.eq_swap]; exact h.first

/-- For fixed center and incident active endpoint, there is at most one
regular excursion. This also applies when the endpoint is approached from
opposite directions in the two putative occurrences. -/
theorem eq_of_arm (D : Family F) {a b : Tri V} (ha : a ∈ regularTrips D.rs) (hb : b ∈ regularTrips D.rs)
    (hm : a.2.1 = b.2.1) {v : V} (hva : v = a.1 ∨ v = a.2.2) (hvb : v = b.1 ∨ v = b.2.2) : a = b := by
  obtain ⟨p,hp,_,hat⟩ := witness D ha
  obtain ⟨q,hq,_,hbt⟩ := witness D hb
  have arm {c : Tri V} {r : Ribbon V} (hr : r ∈ D.rs) (hc : c ∈ r.trips) (hv : v = c.1 ∨ v = c.2.2) :
      s(v,c.2.1) ∈ r.edges := by
    obtain ⟨_,_,_,_,he,he'⟩ := seq_spec r.run r.start (D.good r hr).simple hc
    rcases hv with rfl | rfl
    · exact he
    · exact he'
  have hpq : p = q := by
    by_contra hn
    let R (i j : Ribbon V) := Disjoint i.edges j.edges
    let : Std.Symm R := ⟨fun _ _ h => h.symm⟩
    have hd : D.rs.Pairwise R := List.pairwise_map.mp D.disj
    exact Finset.disjoint_left.mp (hd.forall hp hq hn) (arm hp hat hva) (hm.symm ▸ arm hq hbt hvb)
  subst q
  exact List.inj_on_of_nodup_map ((seq_centers p.run p.start).nodup (D.good p hp).simple) hat hbt hm


end Charge
namespace Charge
open Finset
variable (J : Scene V t)
/-- Choices at one center that mention this key. -/
noncomputable def hits (H : Finset V) (k : Key V) (a : Tri V) :=
  (nb J.E J.core a.2.1).filter fun y => k ∈ hopKeys J H a y

/-- Use the first matching endpoint (either is sufficient if both match). -/
private noncomputable def source (k : Key V) (a : Tri V) : V := if J.cell a.1 = k.1 then a.1 else a.2.2

private theorem source_end (k : Key V) (a : Tri V) : source J k a = a.1 ∨ source J k a = a.2.2 := by
  unfold source; split <;> simp

private noncomputable def atomFor (k : Key V) (a : Tri V) (y : V) : Tri V := (source J k a, a.2.1, y)
private noncomputable def charged (H : Finset V) (k : Key V) (a : Tri V) :=
  (hits J H k a).image (atomFor J k a)

private theorem node_right {y : V} (hy : y ∈ J.core) (H : Finset V) : y ∈ Scene.right H (J.node H y) := by
  by_cases hh : y ∈ H <;> simp [Scene.node, Scene.right, hh, (J.core_spec hy).2]

variable {J} {B : Smooth J} {P : Painted J B} {F : Fans J B P} (D : Family F)

private theorem charged_sub (k : Key V) {a : Tri V} (ha : a ∈ regularTrips D.rs) :
    charged J B.H k a ⊆ (J.atoms B.Z B.H k).filter fun c => c.1 ∈ active J B.Z P.col := by
  intro c hc
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hc
  obtain ⟨hn,hh⟩ := mem_filter.mp hy
  obtain ⟨hycore,he⟩ := mem_filter.mp hn
  obtain ⟨hkey,hne⟩ := mem_filter.mp hh
  have h : k = (J.cell a.1, J.node B.H y) ∨ k = (J.cell a.2.2, J.node B.H y) := by
    simpa only [mem_insert, mem_singleton] using hkey
  have hn' : k.2 = J.node B.H y := h.elim (congrArg Prod.snd) (congrArg Prod.snd)
  have hcell : J.cell (source J k a) = k.1 := by
    unfold source
    split_ifs with hl
    · exact hl
    · exact ((h.resolve_left fun eq => hl (congrArg Prod.fst eq).symm) ▸ rfl)
  have f := trip_facts D ha
  have hs : source J k a ∈ active J B.Z P.col ∧ s(source J k a,a.2.1) ∈ J.E := by
    rcases source_end J k a with hs | hs
    · rw [hs]; exact ⟨f.left,f.first⟩
    · rw [hs]; exact ⟨f.right,f.second⟩
  have hsrc := mem_sdiff.mp (mem_filter.mp hs.1).1
  apply mem_filter.mpr ⟨(Smoothing.atom_spec J).mpr ?_, hs.1⟩
  exact ⟨⟨mem_sdiff.mpr ⟨hcell ▸ (J.core_spec hsrc.1).2, hsrc.2⟩, f.center,
    hn'.symm ▸ node_right J hycore B.H⟩, hne, hs.2, he⟩

private theorem charged_disjoint (k : Key V) :
    ((regularTrips D.rs : Finset (Tri V)) : Set (Tri V)).PairwiseDisjoint (charged J B.H k) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro c hc hc'
  obtain ⟨y,_,rfl⟩ := mem_image.mp hc
  obtain ⟨z,_,eq⟩ := mem_image.mp hc'
  have hl : source J k b = source J k a := congrArg Prod.fst eq
  have hm := congrArg (fun c : Tri V => c.2.1) eq
  exact hab (eq_of_arm D ha hb hm.symm (source_end J k a) (hl ▸ source_end J k b))

/-- Each choice has weight `1/d_l`. Its image atom has the same center, and
the images for distinct excursions are disjoint by arm uniqueness. -/
theorem fractional_load {k : Key V} (hk : k ∈ J.keys B.H) :
    (10^10 : ℝ) * (∑ a ∈ regularTrips D.rs, ∑ _y ∈ hits J B.H k a, (J.d a.2.1 : ℝ)⁻¹) ≤
      J.W B.Z B.H k := by
  apply le_trans _ (P.light k hk)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ = J.mass ((regularTrips D.rs).biUnion (charged J B.H k)) := by
      rw [Scene.mass, sum_biUnion (charged_disjoint D k)]
      apply sum_congr rfl
      intro a _
      rw [charged, sum_image]
      · rfl
      · intro y _ z _ e
        exact congrArg (fun c : Tri V => c.2.2) e
    _ ≤ _ := Smoothing.mass_mono J (biUnion_subset.mpr fun _ ha => charged_sub D k ha)


end Charge
open Finset HubsBuild Label184 Charge
theorem half_supply [Fintype V] (D : Family F) (ht : 1 ≤ t) : Nonempty (Supply D) := by
  classical
  let s := regularTrips D.rs
  -- Irrelevant coordinates have a single dummy choice; `via` is a total function.
  let choices (a : Tri V) := if a ∈ s then nb J.E J.core a.2.1 else {a.1}
  have nonempty (a : Tri V) : (choices a).Nonempty := by
    by_cases ha : a ∈ s
    · simpa only [choices, if_pos ha] using nb_nonempty D ha
    · simp [choices, ha]
  let p (a : Tri V) := uniform (choices a) (nonempty a)
  let Q (k : Key V) (a : Tri V) (y : ↥(choices a)) := k ∈ hopKeys J B.H a y.val
  let q (k : Key V) := J.W B.Z B.H k / (2*10^8)
  have prob (k : Key V) (a : Tri V) (ha : a ∈ s) :
      (p a).prob (Q k a) = ∑ _y ∈ hits J B.H k a, (J.d a.2.1 : ℝ)⁻¹ := by
    change (uniform (choices a) (nonempty a)).prob _ = _
    rw [uniform_prob (choices a) (nonempty a) (fun y => k ∈ hopKeys J B.H a y)]
    simp only [choices, if_pos ha, hits, Scene.d]
    exact sum_congr (filter_congr_decidable ..) fun _ _ => rfl
  have gap (k : Key V) (hk : k ∈ J.keys B.H) : 4 * (∑ a ∈ s, (p a).prob (Q k a)) ≤ q k := by
    rw [sum_congr rfl (prob k)]
    have h := fractional_load D hk
    have hw : 0 ≤ J.W B.Z B.H k := Smoothing.mass_nonneg J _
    dsimp only [q, s]
    linarith only [h, hw]
  obtain ⟨f,bad,few,load⟩ := choose_trim p s (J.keys B.H) Q q gap
  refine ⟨{
    via := fun a => (f a).val
    bad := bad
    few := few.trans (B.count.trans (Nat.pow_le_pow_right ht (by decide)))
    valid := ?_
    demand := ?_ }⟩
  · intro a ha
    have h : a ∈ s := ha
    simpa only [choices, if_pos h] using (f a).property
  · intro k hk
    rw [mul_comm]
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2*10^8)).mp
    apply le_trans _ (load k hk)
    exact Nat.cast_le.mpr (congrArg card (filter_congr_decidable ..)).ge


end EG184.Readying
