import Submission.Lower.CleanPacking

namespace BCResearch
open Function Finset SimpleGraph
noncomputable section

/-- Finite edge-list presentation of a simple rooted graph with independent roots. Name one
    unrooted endpoint of every edge; order the `b` edges. No coloring/balance required. -/
structure Template (r a b : ℕ) where
  inside : Fin b → Fin a
  other : Fin b → Fin r ⊕ Fin a
  nonloop : ∀ j, Sum.inr (inside j) ≠ other j
  simple : Injective (fun j ↦ s(Sum.inr (inside j), other j))

namespace Template

def slot {r a t : ℕ} (i : Fin t) : Fin r ⊕ Fin a → Fin r ⊕ (Fin t × Fin a) :=
  Sum.map id fun u ↦ (i,u)

def edge {r a b t : ℕ} (T : Template r a b) (p : Fin t × Fin b) : Sym2 (Fin r ⊕ (Fin t × Fin a)) :=
  s(Sum.inr (p.1, T.inside p.2), slot p.1 (T.other p.2))

/-- Clean rooted `t`th power (non-induced graph edges). -/
def power {r a b : ℕ} (T : Template r a b) (t : ℕ) : SimpleGraph (Fin r ⊕ (Fin t × Fin a)) :=
  fromEdgeSet (Set.range T.edge)

private lemma drop_slot {r a t : ℕ} (i : Fin t) (v : Fin r ⊕ Fin a) :
    Sum.map id Prod.snd (slot i v) = v := by cases v <;> rfl

private lemma slot_inj {r a t : ℕ} (i : Fin t) : Injective (slot (r := r) (a := a) i) :=
  fun x y h ↦ (drop_slot i x).symm.trans ((congrArg (Sum.map id Prod.snd) h).trans (drop_slot i y))

lemma power_adj {r a b t : ℕ} (T : Template r a b) (i : Fin t) (j : Fin b) :
    (T.power t).Adj (.inr (i,T.inside j)) (slot i (T.other j)) :=
  (fromEdgeSet_adj _).mpr ⟨⟨(i,j), rfl⟩, (slot_inj i).ne (T.nonloop j)⟩

lemma edge_injective {r a b t : ℕ} (T : Template r a b) : Injective (T.edge (t := t)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  have eq := Sym2.eq_iff.mp h
  apply Prod.ext
  · rcases eq with ⟨hh,_⟩ | ⟨hh,_⟩
    · exact congrArg (fun p : Fin t × Fin a ↦ p.1) (Sum.inr.inj hh)
    · generalize T.other l = v at hh; cases v <;> simp_all [slot]
  · apply T.simple
    simpa [edge, Sym2.map_mk, drop_slot] using congrArg (Sym2.map (Sum.map id Prod.snd)) h
end Template

abbrev Tagged (b : ℕ) (E : Type) := Bool × (Fin b → E)

def pointEdge {b : ℕ} {E : Type} (p : (Fin b ⊕ Fin b) → E) : Sym2 (Tagged b E) :=
  s((false, p ∘ Sum.inl), (true, p ∘ Sum.inr))

def level {E : Type} [Field E] {a b d : ℕ} (c : Fin a × Monomials (Fin b ⊕ Fin b) d → E)
    (w : Fin a → E) : SimpleGraph (Tagged b E) := fromEdgeSet (pointEdge '' {p | color c p = w})

/-- Simultaneous cleanness of *all* levels, now stated with Mathlib graph containment. -/
theorem all_levels_free (K : Type) [Field K] {a b r : ℕ} (ha : 0 < a) (T : Template r a b) :
    ∃ t q₀ : ℕ, ∀ (E : Type) [Field E] [Algebra K E] [Fintype E],
      q₀ < Fintype.card E → ∃ c : Fin a × Monomials (Fin b ⊕ Fin b) (tests a b r * b - 1) → E,
        ∀ w, (T.power (t+1)).Free (level c w) := by
  classical
  obtain ⟨t, q₀, good⟩ := clean_packing_bound K a b r
  refine ⟨t, q₀, ?_⟩
  intro E _ _ _ hq
  obtain ⟨c, hc⟩ := good E hq
  refine ⟨c, ?_⟩
  rintro w ⟨F⟩
  let k := t+1
  have ex (p : Fin k × Fin b) : ∃ e : (Fin b ⊕ Fin b) → E, color c e = w ∧
      pointEdge e = (T.edge p).map F :=
    ((fromEdgeSet_adj _).mp (F.toHom.map_rel' (T.power_adj p.1 p.2))).1
  choose e hcolor heq using ex
  have inj : Injective e := fun p q h ↦ T.edge_injective (Sym2.map.injective F.injective <|
    (heq p).symm.trans ((congrArg pointEdge h).trans (heq q)))
  let R := univ.image (fun p : Fin r × Fin b ↦ (F (.inl p.1)).2 p.2)
  let I (i : Fin k) := univ.image (fun p : Fin a × Fin b ↦ (F (.inr (i,p.1))).2 p.2)
  let B (i : Fin k) := univ.image fun j ↦ e (i,j)
  let u : Fin a := ⟨0,ha⟩
  apply Nat.not_succ_le_self t
  apply hc k R I B (fun i ↦ F (.inr (i,u))) w
  · exact card_image_le.trans (by simp [Nat.mul_comm])
  · intro i; exact card_image_le.trans (by simp [Nat.mul_comm])
  · intro i
    have hj : Injective (fun j : Fin b ↦ e (i,j)) := inj.comp (Prod.mk_right_injective i)
    simp [B, card_image_of_injective _ hj]
  · intro i j hij
    apply Finset.disjoint_left.mpr
    rintro x hx hx'; obtain ⟨l,_,rfl⟩ := mem_image.mp hx
    obtain ⟨m,_,hm⟩ := mem_image.mp hx'
    exact hij (congrArg Prod.fst (inj hm)).symm
  · intro i j h; exact congrArg Prod.fst (Sum.inr.inj (F.injective h))
  · intro i j; exact mem_image_of_mem _ (mem_univ (u,j))
  · intro i x hx; obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    refine ⟨?_, hcolor _⟩
    have vert (v : Fin r ⊕ Fin a) (l : Fin b) :
        (F (Template.slot i v)).2 l ∈ R ∨ (F (Template.slot i v)).2 l ∈ I i := by
      cases v with
      | inl v => exact .inl (mem_image_of_mem _ (mem_univ (v,l)))
      | inr v => exact .inr (mem_image_of_mem _ (mem_univ (v,l)))
    have hpair := Sym2.eq_iff.mp (heq (i,j))
    change ( (false, e (i,j) ∘ Sum.inl) = F (.inr (i,T.inside j)) ∧
             (true, e (i,j) ∘ Sum.inr) = F (Template.slot i (T.other j))) ∨
           ( (false, e (i,j) ∘ Sum.inl) = F (Template.slot i (T.other j)) ∧
             (true, e (i,j) ∘ Sum.inr) = F (.inr (i,T.inside j))) at hpair
    rintro (l | l)
    · change (false, e (i,j) ∘ Sum.inl).2 l ∈ R ∨ (false, e (i,j) ∘ Sum.inl).2 l ∈ I i
      rcases hpair with ⟨h,_⟩ | ⟨h,_⟩ <;> rw [h]
      exacts [vert (.inr (T.inside j)) l, vert (T.other j) l]
    · change (true, e (i,j) ∘ Sum.inr).2 l ∈ R ∨ (true, e (i,j) ∘ Sum.inr).2 l ∈ I i
      rcases hpair with ⟨_,h⟩ | ⟨_,h⟩ <;> rw [h]
      exacts [vert (T.other j) l, vert (.inr (T.inside j)) l]

#print axioms all_levels_free
end
end BCResearch
