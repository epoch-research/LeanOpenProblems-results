import FormalConjecturesUtil

/-! # Collared-diamond lift of a finite incidence pattern
A book with at least `b + b/2 + 1` pages, sitting in the `b`-clone of a partial-linear graph,
occupies a strict majority of the clone fiber of its root.  Attaching private books to every
logical point/line and to the two middle posts on each incidence-diamond turns projection back
into an actual injective copy of the incidence pattern.
-/
namespace Erdos713.Collar
open SimpleGraph
open scoped Classical

/-- Opposite sides of every projected square in `G` fold one of its diagonals. -/
abbrev Linear {A : Type*} (G : SimpleGraph A) : Prop :=
  ∀ ⦃x y u v : A⦄, G.Adj x u → G.Adj x v → G.Adj y u → G.Adj y v → x = y ∨ u = v

def width (b : ℕ) : ℕ := b + b / 2 + 1

/-- A simultaneous family of disjoint rows of book pages in a clone graph has distinct
projected centers.  The `u` on each page neighbors the root, `v` neighbors its anchor.
We only need injectivity *within* each page-column family, not joint disjointness with roots. -/
theorem distinct_roots {A T : Type*} {G : SimpleGraph A} (hG : Linear G) {b k : ℕ}
    (hk : width b ≤ k) (root anchor : T → A × Fin b) (u v : T × Fin k → A × Fin b)
    (hu : Function.Injective u) (hv : Function.Injective v)
    (hra : ∀ t, G.Adj (root t).1 (anchor t).1)
    (hru : ∀ t i, G.Adj (root t).1 (u (t,i)).1)
    (hvu : ∀ t i, G.Adj (v (t,i)).1 (u (t,i)).1)
    (hva : ∀ t i, G.Adj (v (t,i)).1 (anchor t).1) : Function.Injective fun t ↦ (root t).1 := by
  classical
  let P (t : T) := Finset.univ.filter fun i : Fin k ↦ (v (t,i)).1 = (root t).1
  have good (t : T) (i : Fin k) : i ∈ P t ↔ (v (t,i)).1 = (root t).1 := by simp [P]
  have fold (t : T) (i : Fin k) (hi : i ∉ P t) : (u (t,i)).1 = (anchor t).1 :=
    (hG (hru t i) (hra t) (hvu t i) (hva t i)).resolve_left fun h ↦ hi ((good t i).2 h.symm)
  have large (t : T) : b / 2 + 1 ≤ (P t).card := by
    have hle : Fintype.card ↥((P t)ᶜ) ≤ Fintype.card (Fin b) := by
      apply Fintype.card_le_of_injective (fun i : ↥((P t)ᶜ) ↦ (u (t, i.val)).2)
      intro i j hij
      apply Subtype.ext
      exact congrArg Prod.snd <| hu <| Prod.ext ((fold t _ (Finset.mem_compl.mp i.property)).trans
        (fold t _ (Finset.mem_compl.mp j.property)).symm) hij
    simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin] at hle
    dsimp [width] at hk
    omega
  let W (t : T) := (P t).image fun i ↦ (v (t,i)).2
  have cardW (t : T) : (W t).card = (P t).card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj he
    exact congrArg Prod.snd <| hv <| Prod.ext (((good t i).mp hi).trans ((good t j).mp hj).symm) he
  intro t s he
  by_contra hne
  have hdis : Disjoint (W t) (W s) := by
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨j,hj,h₂⟩ := Finset.mem_image.mp hw'
    exact hne <| congrArg Prod.fst <| hv <| Prod.ext
      (((good t i).mp hi).trans (he.trans ((good s j).mp hj).symm)) h₂.symm
  have hle := Finset.card_le_univ (W t ∪ W s)
  rw [Finset.card_union_of_disjoint hdis, cardW, cardW, Fintype.card_fin] at hle
  have ht := large t
  have hs := large s
  omega

/-- Points, lines and the two intermediate posts of each diamond carry a private collar. -/
inductive Ctr (P L I : Type*) where
  | point (p : P)
  | line (l : L)
  | post (e : I) (h : Bool)
deriving DecidableEq, Fintype

/-- `k` is the common page count. -/
inductive V (P L I : Type*) (k : ℕ) where
  | root (c : Ctr P L I)
  | port (e : I)
  | anchor (c : Ctr P L I)
  | near (c : Ctr P L I) (i : Fin k)
  | far (c : Ctr P L I) (i : Fin k)
deriving DecidableEq, Fintype

variable {P L I A : Type*} {k : ℕ}

/-- One orientation of the defining edges (orientation not part of the pattern). -/
inductive Arc (X : I → P) (Y : I → L) : V P L I k → V P L I k → Prop
  | spine (c) : Arc X Y (.root c) (.anchor c)
  | near (c) (i) : Arc X Y (.root c) (.near c i)
  | middle (c) (i) : Arc X Y (.near c i) (.far c i)
  | far (c) (i) : Arc X Y (.far c i) (.anchor c)
  | leg (e) (h) : Arc X Y (.root (.point (X e))) (.root (.post e h))
  | split (e) (h) : Arc X Y (.root (.post e h)) (.port e)
  | endWire (e) : Arc X Y (.port e) (.root (.line (Y e)))

def gadget (X : I → P) (Y : I → L) (k : ℕ) : SimpleGraph (V P L I k) :=
  .fromRel (Arc X Y)

def centerSide : Ctr P L I → Bool
  | .point _ => false
  | .line _ | .post .. => true

def side : V P L I k → Bool
  | .root c | .far c _ => centerSide c
  | .anchor c | .near c _ => !(centerSide c)
  | .port _ => false

variable {X : I → P} {Y : I → L}

lemma Arc.diff {v w : V P L I k} (h : Arc X Y v w) : side v ≠ side w := by
  cases h <;> simp [side, centerSide]

lemma Arc.adj {v w : V P L I k} (h : Arc X Y v w) : (gadget X Y k).Adj v w :=
  ⟨fun he ↦ h.diff (congrArg side he), .inl h⟩

theorem bip (X : I → P) (Y : I → L) (k : ℕ) : (gadget X Y k).IsBipartite := by
  refine ⟨Coloring.mk (fun v ↦ if side v then 1 else 0) ?_⟩
  rintro v w ⟨_, h | h⟩
  · have := h.diff
    cases e : side v <;> cases f : side w <;> simp_all
  · have := h.diff
    cases e : side v <;> cases f : side w <;> simp_all

/-- Universal introduction rule for building a copy of the gadget. -/
def copy_of_labels {G : SimpleGraph A} (f : V P L I k → A) (hf : Function.Injective f)
    (spine : ∀ c, G.Adj (f (.root c)) (f (.anchor c)))
    (near : ∀ c i, G.Adj (f (.root c)) (f (.near c i)))
    (middle : ∀ c i, G.Adj (f (.near c i)) (f (.far c i)))
    (far : ∀ c i, G.Adj (f (.far c i)) (f (.anchor c)))
    (leg : ∀ e h, G.Adj (f (.root (.point (X e)))) (f (.root (.post e h))))
    (split : ∀ e h, G.Adj (f (.root (.post e h))) (f (.port e)))
    (endWire : ∀ e, G.Adj (f (.port e)) (f (.root (.line (Y e))))) :
    Copy (gadget X Y k) G := by
  have arc {v w} (h : Arc X Y v w) : G.Adj (f v) (f w) := by
    cases h <;> first | apply spine | apply near | apply middle | apply far | apply leg | apply split | apply endWire
  refine ⟨⟨f, ?_⟩, hf⟩
  rintro v w ⟨_, h | h⟩
  · exact arc h
  · exact (arc h).symm

/-- An ordinary bipartite pattern given by an explicit incidence list.  Parallel entries
simply define the same edge. -/
inductive Inc (X : I → P) (Y : I → L) : P ⊕ L → P ⊕ L → Prop
  | wire (e : I) : Inc X Y (.inl (X e)) (.inr (Y e))

def pat (X : I → P) (Y : I → L) : SimpleGraph (P ⊕ L) := .fromRel (Inc X Y)

abbrev clone (G : SimpleGraph A) (b : ℕ) : SimpleGraph (A × Fin b) := G.comap Prod.fst

private def core : P ⊕ L → Ctr P L I
  | .inl p => .point p
  | .inr l => .line l

private lemma core_injective : Function.Injective (core (P := P) (L := L) (I := I)) := by
  rintro (p | l) (p' | l') h <;> simp_all [core]

/-- Projection of a collared-diamond gadget determines an actual copy of its unsplit
logical graph in the base partial-linear graph. -/
noncomputable def project {G : SimpleGraph A} (hG : Linear G) {b : ℕ} (hk : width b ≤ k)
    (f : Copy (gadget X Y k) (clone G b)) : Copy (pat X Y) G := by
  let F (c : Ctr P L I) := (f (.root c)).1
  have hom {v w} (h : Arc X Y v w) : G.Adj (f v).1 (f w).1 := f.toHom.map_rel' h.adj
  have inj : Function.Injective F := by
    apply distinct_roots hG hk (fun c ↦ f (.root c)) (fun c ↦ f (.anchor c))
      (fun z ↦ f (.near z.1 z.2)) (fun z ↦ f (.far z.1 z.2))
    · rintro ⟨c,i⟩ ⟨d,j⟩ he
      simpa only [V.near.injEq, Prod.mk.injEq] using f.injective he
    · rintro ⟨c,i⟩ ⟨d,j⟩ he
      simpa only [V.far.injEq, Prod.mk.injEq] using f.injective he
    · exact fun c ↦ hom (.spine c)
    · exact fun c i ↦ hom (.near c i)
    · exact fun c i ↦ (hom (.middle c i)).symm
    · exact fun c i ↦ hom (.far c i)
  have hp (e : I) : F (.point (X e)) = (f (.port e)).1 := by
    apply (hG (hom (.leg e false)) (hom (.leg e true))
      (hom (.split e false)).symm (hom (.split e true)).symm).resolve_right
    intro he
    have := inj (show F (.post e false) = F (.post e true) from he)
    simp at this
  have map {v w} (h : Inc X Y v w) : G.Adj (F (core v)) (F (core w)) := by
    cases h with
    | wire e =>
      change G.Adj (F (.point (X e))) (F (.line (Y e)))
      rw [hp]
      exact hom (.endWire e)
  refine ⟨⟨F ∘ core, ?_⟩, inj.comp core_injective⟩
  rintro v w ⟨_, h | h⟩
  · exact map h
  · exact (map h).symm

theorem gadget_free {G : SimpleGraph A} (hG : Linear G) {b : ℕ} (hk : width b ≤ k)
    (hF : (pat X Y).Free G) : (gadget X Y k).Free (clone G b) :=
  fun ⟨f⟩ ↦ hF ⟨project hG hk f⟩

/-- A collar contains a pair of edges at its root, even with only one page. -/
theorem two_edges [Fintype P] [Fintype L] [Fintype I] (c : Ctr P L I) (hk : 0 < k) :
    2 ≤ (gadget X Y k).edgeFinset.card := by
  classical
  let H := gadget X Y k
  refine le_trans ?_ (H.degree_le_card_edgeFinset (.root c))
  rw [← H.card_neighborFinset_eq_degree]
  apply Finset.one_lt_card_iff.mpr
  refine ⟨.anchor c, .near c ⟨0,hk⟩, (H.mem_neighborFinset _ _).mpr (Arc.spine c).adj,
    (H.mem_neighborFinset _ _).mpr (Arc.near c ⟨0,hk⟩).adj, by simp⟩

/-- Number of neighbors is multiplied by `b` under cloning. -/
lemma degree_clone (G : SimpleGraph A) [Fintype A] (b : ℕ) (v : A × Fin b) :
    (clone G b).degree v = G.degree v.1 * b := by
  classical
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
  let e : (clone G b).neighborSet v ≃ (G.neighborSet v.1 × Fin b) :=
    ⟨fun t ↦ (⟨t.val.1,t.property⟩,t.val.2), fun t ↦ ⟨(t.1.val,t.2),t.1.property⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin]

lemma edges_clone (G : SimpleGraph A) [Fintype A] (b : ℕ) :
    (clone G b).edgeFinset.card = b^2 * G.edgeFinset.card := by
  classical
  apply Nat.mul_left_cancel zero_lt_two
  calc
    _ = ∑ v : A × Fin b, (clone G b).degree v := (clone G b).sum_degrees_eq_twice_card_edges.symm
    _ = ∑ v : A, b * (G.degree v * b) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      calc
        _ = ∑ _j : Fin b, G.degree x * b := Finset.sum_congr rfl fun j _ ↦ degree_clone G b (x,j)
        _ = _ := by simp
    _ = b * ((∑ v : A, G.degree v) * b) := by rw [Finset.sum_mul, Finset.mul_sum]
    _ = _ := by rw [G.sum_degrees_eq_twice_card_edges]; ring

theorem ext_lower {G : SimpleGraph A} [Fintype A] (hG : Linear G) {b : ℕ} (hk : width b ≤ k)
    (hF : (pat X Y).Free G) :
    b^2 * G.edgeFinset.card ≤ extremalNumber (Fintype.card A * b) (gadget X Y k) := by
  classical
  have h := card_edgeFinset_le_extremalNumber (gadget_free hG hk hF)
  simpa only [edges_clone, Fintype.card_prod, Fintype.card_fin] using h

/-- Apply a hypothetical answer on `Fin q` directly to the finite gadget type. -/
theorem from_conjecture [Fintype P] [Fintype L] [Fintype I] (c₀ : Ctr P L I) (hk : 0 < k)
    (hyp : ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.IsBipartite → 2 ≤ G.edgeFinset.card →
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧ Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => (extremalNumber n G : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ α)) :
      ∃ α c : ℝ, α ∈ Set.Ico 1 2 ∧ 0 < c ∧ Asymptotics.IsEquivalent Filter.atTop
        (fun n : ℕ => (extremalNumber n (gadget X Y k) : ℝ)) (fun n : ℕ => c * (n : ℝ) ^ α) := by
  classical
  let H := gadget X Y k
  let e := Fintype.equivFin (V P L I k)
  let H' := H.comap e.symm
  let E : H' ≃g H := Iso.comap e.symm H
  obtain ⟨cl⟩ := bip X Y k
  have he : 2 ≤ H'.edgeFinset.card := E.card_edgeFinset_eq.symm ▸ two_edges c₀ hk
  obtain ⟨a,c,ha,hc,h⟩ := hyp _ H' ⟨cl.comp E.toHom⟩ he
  exact ⟨a,c,ha,hc,by simpa only [extremalNumber_congr_right E] using h⟩

end Erdos713.Collar
