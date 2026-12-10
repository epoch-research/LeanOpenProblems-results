import Submission.Ribbon184

/-! The two active arms of a regular excursion. A shared arm forces two
excursions into the same ribbon, where its center occurs only once. -/
namespace EG184.HubsBuild
set_option linter.style.openClassical false
open scoped Classical
universe u
variable {V : Type u} {t : ℕ} {J : Scene V t} {B : Smooth J} {P : Painted J B} {F : Fans J B P}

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

private theorem witness (D : Rough F) {a : Tri V} (ha : a ∈ regularTrips D.rs) :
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

theorem trip_facts (D : Rough F) {a : Tri V} (ha : a ∈ regularTrips D.rs) : TripFacts J B P a := by
  obtain ⟨p,hp,⟨g,hg⟩,hat⟩ := witness D ha
  have ok := D.good p hp
  obtain ⟨hl,hr,hm,hne,e₁,e₂⟩ := seq_spec p.run p.start ok.simple hat
  have sub : p.edges ⊆ J.E := fun e he => (Finset.mem_sdiff.mp (Finset.mem_filter.mp (ok.sub he)).1).1
  exact ⟨ok.activeAnc _ hl, ok.activeAnc _ hr,
    Finset.mem_sdiff.mpr ⟨(J.onE _ _ (sub e₁)).2.1, (ok.reg g hg _ hm).1⟩, hne, sub e₁, sub e₂⟩

theorem nb_nonempty (D : Rough F) {a : Tri V} (ha : a ∈ regularTrips D.rs) :
    (nb J.E J.core a.2.1).Nonempty := by
  have h := trip_facts D ha
  apply Exists.intro a.1 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (Finset.mem_filter.mp h.left).1).1, ?_⟩)
  rw [Sym2.eq_swap]; exact h.first

/-- For fixed center and incident active endpoint, there is at most one
regular excursion. This also applies when the endpoint is approached from
opposite directions in the two putative occurrences. -/
theorem eq_of_arm (D : Rough F) {a b : Tri V} (ha : a ∈ regularTrips D.rs) (hb : b ∈ regularTrips D.rs)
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

end EG184.HubsBuild
