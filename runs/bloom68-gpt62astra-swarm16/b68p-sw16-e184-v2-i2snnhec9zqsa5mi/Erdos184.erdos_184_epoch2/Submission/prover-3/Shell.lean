import FormalConjecturesUtil

/-!
# Layered host extraction with a sparse boundary

A high back-degree shell enlarges a core. Either only boundedly many targets
per host vertex have high degree to the current host, or one can add them all
as a new layer and grow the host geometrically.  This module uses prescribed
decreasing thresholds; no numerical estimates are baked into the construction.
-/

namespace EGShell
open SimpleGraph
open scoped Classical
universe u
variable {V : Type u} [DecidableEq V]

/-- The neighbors of a vertex in a finite vertex set. -/
noncomputable def adjIn (G : SimpleGraph V) (s : Finset V) (x : V) : Finset V :=
  s.filter (G.Adj x)

@[simp] theorem mem_adjIn {G : SimpleGraph V} {s : Finset V} {x y : V} :
    y ∈ adjIn G s x ↔ y ∈ s ∧ G.Adj x y := by simp [adjIn]

theorem adjIn_mono (G : SimpleGraph V) {s t : Finset V} (hst : s ⊆ t) (x : V) :
    adjIn G s x ⊆ adjIn G t x := by
  intro y hy
  exact mem_adjIn.mpr ⟨hst (mem_adjIn.mp hy).1, (mem_adjIn.mp hy).2⟩

/-- Backward neighbors in a ranked, finite host. -/
noncomputable def preds (G : SimpleGraph V) (B : Finset V) (rank : V → ℕ) (x : V) : Finset V :=
  (adjIn G B x).filter (fun y ↦ rank y < rank x)

@[simp] theorem mem_preds {G : SimpleGraph V} {B : Finset V} {rank : V → ℕ} {x y : V} :
    y ∈ preds G B rank x ↔ y ∈ B ∧ G.Adj x y ∧ rank y < rank x := by
  simp [preds, and_assoc]

/-- Data witnessing that every positive-rank port has many neighbors at an
    earlier rank.  Rank zero within the host means precisely the core. -/
structure Backed (G : SimpleGraph V) (H B : Finset V) (depth cap : ℕ) where
  rank : V → ℕ
  core_sub : H ⊆ B
  is_core : ∀ x ∈ B, rank x = 0 ↔ x ∈ H
  rank_le : ∀ x ∈ B, rank x ≤ depth
  many : ∀ x ∈ B, x ∉ H → cap ≤ (preds G B rank x).card

/-- The initial host has only a core. -/
def Backed.start (G : SimpleGraph V) (H : Finset V) (cap : ℕ) : Backed G H H 0 cap where
  rank := fun _ ↦ 0
  core_sub := Finset.Subset.rfl
  is_core := fun _ hx ↦ ⟨fun _ ↦ hx, fun _ ↦ rfl⟩
  rank_le := fun _ _ ↦ le_rfl
  many := fun _ hx hnx ↦ (hnx hx).elim

/-- Attach disjoint new ports, with sufficiently many neighbors in the whole
    previous host. Earlier layers retain the same rank and neighbors. -/
noncomputable def Backed.extend {G : SimpleGraph V} {H B : Finset V} {d cap : ℕ}
    (h : Backed G H B d cap) (X : Finset V) (dX : Disjoint B X) {newCap : ℕ}
    (hcap : newCap ≤ cap) (hX : ∀ x ∈ X, newCap ≤ (adjIn G B x).card) :
    Backed G H (B ∪ X) (d+1) newCap where
  rank x := if x ∈ X then d+1 else h.rank x
  core_sub := h.core_sub.trans Finset.subset_union_left
  is_core := by
    intro x hx
    by_cases hm : x ∈ X
    · have hn : x ∉ H := fun hp ↦ Finset.disjoint_left.mp dX (h.core_sub hp) hm
      simp [hm, hn]
    · simpa [hm] using h.is_core x ((Finset.mem_union.mp hx).resolve_right hm)
  rank_le := by
    intro x hx
    by_cases hm : x ∈ X
    · simp [hm]
    · simp only [hm, if_false]; exact Nat.le_succ_of_le (h.rank_le _ ((Finset.mem_union.mp hx).resolve_right hm))
  many := by
    intro x hx hn
    by_cases hm : x ∈ X
    · refine (hX _ hm).trans (Finset.card_le_card ?_)
      intro y hy
      obtain ⟨yb, hxy⟩ := mem_adjIn.mp hy
      have yn := Finset.disjoint_left.mp dX yb
      exact mem_preds.mpr ⟨Finset.mem_union_left _ yb, hxy, by simp [hm, yn, Nat.lt_succ_of_le (h.rank_le _ yb)]⟩
    · refine hcap.trans ((h.many _ ((Finset.mem_union.mp hx).resolve_right hm) hn).trans (Finset.card_le_card ?_))
      intro y hy
      obtain ⟨yb,hxy,hr⟩ := mem_preds.mp hy
      have yn := Finset.disjoint_left.mp dX yb
      exact mem_preds.mpr ⟨Finset.mem_union_left _ yb, hxy, by simpa [hm,yn] using hr⟩

/-- Candidates in a scope that could form the next layer. -/
noncomputable def targets (G : SimpleGraph V) (scope B : Finset V) (k : ℕ) : Finset V :=
  (scope \ B).filter (fun x ↦ k ≤ (adjIn G B x).card)

@[simp] theorem mem_targets {G : SimpleGraph V} {scope B : Finset V} {k : ℕ} {x : V} :
    x ∈ targets G scope B k ↔ x ∈ scope ∧ x ∉ B ∧ k ≤ (adjIn G B x).card := by
  simp [targets, and_assoc]

theorem targets_disj (G : SimpleGraph V) (scope B : Finset V) (k : ℕ) :
    Disjoint B (targets G scope B k) :=
  Finset.disjoint_left.mpr (fun _ hb ht ↦ (mem_targets.mp ht).2.1 hb)

/-- Repeated attachment, greedy with respect to the thresholds `k (j+1)`. -/
noncomputable def stages (G : SimpleGraph V) (scope H : Finset V) (k : ℕ → ℕ) : ℕ → Finset V
  | 0 => H
  | j+1 => stages G scope H k j ∪ targets G scope (stages G scope H k j) (k (j+1))

theorem stages_sub (G : SimpleGraph V) {scope H : Finset V} (hH : H ⊆ scope)
    (k : ℕ → ℕ) (j : ℕ) : stages G scope H k j ⊆ scope := by
  induction j with
  | zero => exact hH
  | succ j ih =>
    change stages G scope H k j ∪ targets G scope (stages G scope H k j) (k (j+1)) ⊆ scope
    exact Finset.union_subset ih (fun _ hx ↦ (mem_targets.mp hx).1)

noncomputable def stagesBacked (G : SimpleGraph V) (scope H : Finset V) (k : ℕ → ℕ)
    (hk : ∀ j, k (j+1) ≤ k j) : (j : ℕ) → Backed G H (stages G scope H k j) j (k j)
  | 0 => Backed.start G H _
  | j+1 => (stagesBacked G scope H k hk j).extend _ (targets_disj _ _ _ _) (hk j)
      (fun _ hx ↦ (mem_targets.mp hx).2.2)

/-- At some level before `J`, the affordable heavy-target set has size at most
`M` times the host size. Every other target has fewer than the next threshold
many neighbors in the host. -/
theorem exists_host (G : SimpleGraph V) {scope H : Finset V} (hH : H ⊆ scope)
    (k : ℕ → ℕ) (hk : ∀ j, k (j+1) ≤ k j) {M J : ℕ}
    (hgrow : scope.card < M^J * H.card) :
    ∃ j < J, ∃ B X : Finset V, B ⊆ scope ∧ X ⊆ scope ∧ Disjoint B X ∧
      X.card ≤ M * B.card ∧ (∀ y ∈ scope \ (B ∪ X), (adjIn G B y).card ≤ k (j+1)) ∧
      Nonempty (Backed G H B j (k j)) := by
  classical
  let b := stages G scope H k
  let x := fun j ↦ targets G scope (b j) (k (j+1))
  have hw : ∃ j < J, (x j).card ≤ M * (b j).card := by
    by_contra! hn
    have grow (j : ℕ) (hj : j ≤ J) : M^j * H.card ≤ (b j).card := by
      induction j with
      | zero => simp [b,stages]
      | succ j ih =>
        have hj' : j < J := hj
        have lt := hn j hj'
        rw [pow_succ', Nat.mul_assoc]
        have sub : x j ⊆ b (j+1) := Finset.subset_union_right
        exact (Nat.mul_le_mul_left _ (ih (Nat.le_of_lt hj'))).trans (lt.le.trans (Finset.card_le_card sub))
    have := (grow J le_rfl).trans (Finset.card_le_card (stages_sub G hH k J))
    omega
  obtain ⟨j,hj,hx⟩ := hw
  refine ⟨j,hj,b j,x j,stages_sub G hH k _,fun _ hm ↦ (mem_targets.mp hm).1,
    targets_disj _ _ _ _,hx,?_,⟨stagesBacked _ _ _ _ hk _⟩⟩
  intro y hy
  obtain ⟨hs,hn⟩ := Finset.mem_sdiff.mp hy
  have hb : y ∉ b j := fun h ↦ hn (Finset.mem_union_left _ h)
  have hnot : y ∉ x j := fun h ↦ hn (Finset.mem_union_right _ h)
  exact Nat.le_of_not_ge fun hl ↦ hnot (mem_targets.mpr ⟨hs,hb,hl⟩)

/-- The finite family of shell target tests needed for the reservoir. -/
noncomputable def Backed.tests {G : SimpleGraph V} {H B : Finset V} {d k : ℕ}
    (b : Backed G H B d k) : Finset (Finset V) :=
  (B \ H).image (preds G B b.rank)

lemma Backed.card_tests_le {G : SimpleGraph V} {H B : Finset V} {d k : ℕ}
    (b : Backed G H B d k) : b.tests.card ≤ B.card :=
  Finset.card_image_le.trans (Finset.card_le_card Finset.sdiff_subset)

lemma Backed.test_spec {G : SimpleGraph V} {H B : Finset V} {d k : ℕ}
    (b : Backed G H B d k) {t : Finset V} (ht : t ∈ b.tests) :
    t ⊆ B ∧ k ≤ t.card := by
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp ht
  obtain ⟨hb,hn⟩ := Finset.mem_sdiff.mp hx
  exact ⟨fun y hy ↦ (mem_preds.mp hy).1, b.many _ hb hn⟩

/-- The edges made available to a host's router; in particular there is no
    edge of a packed graph on two endpoints outside the reserve. -/
noncomputable def reserveGraph (G : SimpleGraph V) (B U : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ B ∧ y ∈ B ∧ (x ∈ U ∨ y ∈ U)
  symm.symm _ _ := fun ⟨h,hx,hy,hu⟩ ↦ ⟨h.symm,hy,hx,hu.symm⟩
  loopless.irrefl x h := h.1.ne rfl

@[simp] theorem reserve_adj {G : SimpleGraph V} {B U : Finset V} {x y : V} :
    (reserveGraph G B U).Adj x y ↔ G.Adj x y ∧ x ∈ B ∧ y ∈ B ∧ (x ∈ U ∨ y ∈ U) := Iff.rfl

lemma reserve_le (G : SimpleGraph V) (B U : Finset V) : reserveGraph G B U ≤ G :=
  fun _ _ h ↦ h.1

lemma reserve_mono (G : SimpleGraph V) {B B' U U' : Finset V} (hb : B ⊆ B') (hu : U ⊆ U') :
    reserveGraph G B U ≤ reserveGraph G B' U' :=
  fun _ _ ⟨a,x,y,h⟩ ↦ ⟨a,hb x,hb y,h.imp (fun z ↦ hu z) (fun z ↦ hu z)⟩

section Route
variable [Fintype V]

/-- A walk from `x` to some core vertex, of length at most `rank x`, can
    avoid the forbidden vertices and the used edges while all moves go to
    sampled earlier-rank vertices. Works with the reserve graph itself. -/
lemma Backed.arm {G R : SimpleGraph V} {H B U : Finset V} {d k : ℕ}
    (b : Backed G H B d k) (used : SimpleGraph V) (F : Finset V) (degBound : ℕ)
    (hR : reserveGraph G B U ≤ R)
    (hused : ∀ x ∈ B, used.degree x ≤ degBound)
    (hit : ∀ t ∈ b.tests, F.card + degBound < (t ∩ U).card)
    (x : V) (xb : x ∈ B) (xf : x ∉ F) :
    ∃ y ∈ H, ∃ p : (R \ used).Walk x y, p.length ≤ b.rank x ∧
      ∀ w ∈ p.support, w ∉ F ∧ (w = x ∨ w ∈ U) := by
  classical
  by_cases xh : x ∈ H
  · refine ⟨x,xh,.nil,Nat.zero_le _,?_⟩
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact ⟨xf,Or.inl rfl⟩
  have hp := hit (preds G B b.rank x) (Finset.mem_image_of_mem _ (Finset.mem_sdiff.mpr ⟨xb,xh⟩))
  have hsize : (F ∪ used.neighborFinset x).card ≤ F.card + degBound :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_left (hused x xb) _)
  have hn : ¬ (preds G B b.rank x ∩ U) ⊆ F ∪ used.neighborFinset x :=
    fun h ↦ (not_lt_of_ge ((Finset.card_le_card h).trans hsize)) hp
  obtain ⟨y,hy,hfy⟩ := Finset.not_subset.mp hn
  obtain ⟨hy',yu⟩ := Finset.mem_inter.mp hy
  obtain ⟨yb,xya,ry⟩ := mem_preds.mp hy'
  have yf : y ∉ F := fun h ↦ hfy (Finset.mem_union_left _ h)
  have hu : ¬ used.Adj x y := fun h ↦ hfy (Finset.mem_union_right _ ((used.mem_neighborFinset x y).mpr h))
  have hxy : (R \ used).Adj x y := ⟨hR ⟨xya,xb,yb,Or.inr yu⟩,hu⟩
  obtain ⟨z,zh,p,hpL,hpS⟩ := b.arm used F degBound hR hused hit y yb yf
  refine ⟨z,zh,p.cons hxy,by simp; omega,?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | h
  · exact ⟨xf,Or.inl rfl⟩
  · obtain ⟨wf,hw'⟩ := hpS w h
    exact ⟨wf, Or.inr (hw'.elim (fun e ↦ e ▸ yu) id)⟩
termination_by b.rank x

/-- A successful path of bounded length, protecting every ordinary vertex
other than the endpoints by staying in `U`. -/
def HasConnector (R used : SimpleGraph V) (U F : Finset V) (x y : V) (len : ℕ) : Prop :=
  ∃ p : (R \ used).Walk x y, p.IsPath ∧ p.length ≤ len ∧
    ∀ z ∈ p.support, z ∉ F ∧ (z = x ∨ z = y ∨ z ∈ U)

/-- Lift a connection between any two core vertices to a connection between
    arbitrary host ports. Using `bypass` removes any collisions between the
    two arms and the core connection. The containing graph `R` may be exactly
    `reserveGraph G B U`, as then *every* connector edge is incident to `U`. -/
theorem Backed.route {G R : SimpleGraph V} {H B U : Finset V} {d k : ℕ}
    (b : Backed G H B d k) (used : SimpleGraph V) (F : Finset V) {degBound coreLen : ℕ}
    (hR : reserveGraph G B U ≤ R)
    (hused : ∀ x ∈ B, used.degree x ≤ degBound)
    (hit : ∀ t ∈ b.tests, F.card + degBound < (t ∩ U).card)
    (hcore : ∀ a ∈ H, ∀ c ∈ H, a ∉ F → c ∉ F → HasConnector R used U F a c coreLen)
    (x : V) (xb : x ∈ B) (xf : x ∉ F) (y : V) (yb : y ∈ B) (yf : y ∉ F) :
    HasConnector R used U F x y (2*d + coreLen) := by
  classical
  obtain ⟨a,aH,p,hp,hps⟩ := b.arm used F degBound hR hused hit x xb xf
  obtain ⟨c,cH,q,hq,hqs⟩ := b.arm used F degBound hR hused hit y yb yf
  have ha := hps a p.end_mem_support
  have hc := hqs c q.end_mem_support
  obtain ⟨r,hr,hL,hrs⟩ := hcore _ aH _ cH ha.1 hc.1
  let t := (p.append r).append q.reverse
  refine ⟨t.bypass,t.bypass_isPath,t.length_bypass_le_length.trans ?_,?_⟩
  · have px := b.rank_le x xb
    have qy := b.rank_le y yb
    simp only [t,Walk.length_append,Walk.length_reverse]; omega
  · intro z hz
    have hs := t.support_bypass_subset_support hz
    rcases (Walk.mem_support_append_iff _ _).mp hs with hl | hr
    · rcases (Walk.mem_support_append_iff _ _).mp hl with h | h
      · exact (hps z h).imp_right (Or.imp_right Or.inr)
      · obtain ⟨zf,za|zc|zu⟩ := hrs z h
        · subst z; exact ⟨zf,ha.2.imp_right Or.inr⟩
        · subst z; exact ⟨zf, Or.inr hc.2⟩
        · exact ⟨zf, Or.inr (Or.inr zu)⟩
    · rw [Walk.support_reverse, List.mem_reverse] at hr
      exact (hqs _ hr).imp_right Or.inr

end Route
end EGShell
