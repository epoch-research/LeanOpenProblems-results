import Submission.KernelPaths

/-! Binary phase extension and short obstruction paths for a finite coloring. -/

namespace E74
namespace Kernel

open SimpleGraph
universe u
variable {V : Type u}

/-- Defects of a coloring restricted to a finite vertex set, still represented
as ordered pairs of vertices of the original graph. -/
noncomputable def localDefects (G : SimpleGraph V) (T : Finset V) (q : V → Bool) :
    Finset (V × V) := by
  classical
  exact (T.product T).filter (fun e => G.Adj e.1 e.2 ∧ q e.1 = q e.2)

@[simp] lemma mem_localDefects (G : SimpleGraph V) (T : Finset V) (q : V → Bool)
    (x y : V) :
    (x,y) ∈ localDefects G T q ↔ x ∈ T ∧ y ∈ T ∧ G.Adj x y ∧ q x = q y := by
  classical
  simp [localDefects, and_assoc]

lemma localDefects_symm {G : SimpleGraph V} {T : Finset V} {q : V → Bool} {x y : V}
    (h : (x,y) ∈ localDefects G T q) : (y,x) ∈ localDefects G T q := by
  rw [mem_localDefects] at h ⊢
  exact ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩

lemma localDefects_card (G : SimpleGraph V) (T : Finset V) (q : V → Bool) :
    (localDefects G T q).card = cost (G.induce (T : Set V)) (fun v => q v.val) := by
  classical
  let f : ({v // v ∈ T} × {v // v ∈ T}) → V × V := fun e => (e.1.val, e.2.val)
  have hf : Function.Injective f := by
    intro a b hab
    apply Prod.ext
    · exact Subtype.ext (congrArg Prod.fst hab)
    · exact Subtype.ext (congrArg Prod.snd hab)
  have him : (localDefects G T q : Set (V × V)) =
      f '' defects (G.induce (T : Set V)) (fun v => q v.val) := by
    ext e
    constructor
    · intro he
      obtain ⟨hx, hy, he, hq⟩ := (mem_localDefects G T q e.1 e.2).mp he
      exact ⟨(⟨e.1,hx⟩,⟨e.2,hy⟩), ⟨he,hq⟩, rfl⟩
    · rintro ⟨⟨x,y⟩, h, rfl⟩
      exact (mem_localDefects G T q x.val y.val).mpr ⟨x.property,y.property,h.1,h.2⟩
  rw [← Set.ncard_coe_finset, him, Set.ncard_image_of_injective _ hf]
  rfl

lemma localDefects_mono {G : SimpleGraph V} {T U : Finset V} {q r : V → Bool}
    (hTU : T ⊆ U) (heq : ∀ v ∈ T, q v = r v) :
    localDefects G T q ⊆ localDefects G U r := by
  rintro ⟨x,y⟩ h
  obtain ⟨hx,hy,ha,hq⟩ := (mem_localDefects G T q x y).mp h
  exact (mem_localDefects G U r x y).mpr
    ⟨hTU hx, hTU hy, ha, (heq x hx).symm.trans (hq.trans (heq y hy))⟩

/-- Difference from the reference bipartition. -/
def phase (p q : V → Bool) (v : V) : Bool := Bool.xor (p v) (q v)

lemma phase_eq_of_ne {a b c d : Bool} (hab : a ≠ b) (hcd : c ≠ d) :
    Bool.xor a c = Bool.xor b d := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

/-- A consistent assignment of phases to terminals extends constantly over
connected components. -/
lemma extend_phase (H : SimpleGraph V) (S : Finset V) (f : V → Bool)
    (hcons : ∀ a ∈ S, ∀ b ∈ S, H.Reachable a b → f a = f b) :
    ∃ g : V → Bool, (∀ a ∈ S, g a = f a) ∧
      ∀ a b, H.Reachable a b → g a = g b := by
  classical
  let P : V → Prop := fun v => ∃ t ∈ S, H.Reachable v t ∧ f t = true
  let g : V → Bool := fun v => decide (P v)
  refine ⟨g, ?_, ?_⟩
  · intro a ha
    by_cases hf : f a = true
    · have hp : P a := ⟨a,ha,.rfl,hf⟩
      simp [g, hp, hf]
    · have hp : ¬ P a := by
        rintro ⟨t,ht,hat,hft⟩
        exact hf ((hcons a ha t ht hat).trans hft)
      have hf' : f a = false := Bool.eq_false_iff.mpr hf
      simp [g, hp, hf']
  · intro a b hab
    have hiff : P a ↔ P b := by
      constructor
      · rintro ⟨t,ht,hat,hft⟩
        exact ⟨t,ht,hab.symm.trans hat,hft⟩
      · rintro ⟨t,ht,hbt,hft⟩
        exact ⟨t,ht,hab.trans hbt,hft⟩
    simp only [g, hiff]

lemma beta_le_of_consistent [Finite V] (G : SimpleGraph V) (p q : V → Bool)
    (S T : Finset V) (hST : S ⊆ T)
    (hdef : ∀ ⦃x y⦄, G.Adj x y → p x = p y → x ∈ S)
    (hcons : ∀ a ∈ S, ∀ b ∈ S,
      (avoid (goodGraph G p) (localDefects G T q)).Reachable a b →
      phase p q a = phase p q b) :
    beta G ≤ (localDefects G T q).card := by
  classical
  let Z := localDefects G T q
  let H := avoid (goodGraph G p) Z
  obtain ⟨g, hgS, hg⟩ := extend_phase H S (phase p q) hcons
  let r : V → Bool := fun v => Bool.xor (p v) (g v)
  have hrS : ∀ a ∈ S, r a = q a := by
    intro a ha
    dsimp [r]
    rw [hgS a ha]
    dsimp [phase]
    cases p a <;> cases q a <;> rfl
  have hsub : defects G r ⊆ (Z : Set (V × V)) := by
    rintro ⟨x,y⟩ ⟨hxy,hrxy⟩
    by_cases hp : p x = p y
    · have hx := hdef hxy hp
      have hy := hdef hxy.symm hp.symm
      apply (mem_localDefects G T q x y).mpr
      exact ⟨hST hx,hST hy,hxy,(hrS x hx).symm.trans (hrxy.trans (hrS y hy))⟩
    · by_contra hz
      have hzy : (y,x) ∉ Z := fun h => hz (localDefects_symm h)
      have ha : H.Adj x y := ⟨⟨hxy,hp⟩,hz,hzy⟩
      have hgxy := hg x y ha.reachable
      have hne : r x ≠ r y := by
        dsimp [r]
        rw [hgxy]
        cases hx : p x <;> cases hy : p y <;> cases hg : g y <;> simp_all
      exact hne hrxy
  exact (beta_le_cost G r).trans (by
    simpa [cost] using Set.ncard_le_ncard hsub)

/-- Failure of extension is witnessed by a short surviving path between
terminals whose prescribed binary phases disagree. -/
lemma exists_obstruction [Finite V] (G : SimpleGraph V) (p q : V → Bool)
    (S T : Finset V) (D : ℕ) (hST : S ⊆ T)
    (hdef : ∀ ⦃x y⦄, G.Adj x y → p x = p y → x ∈ S)
    (cover : ∀ v : V, ∃ t : V, t ∈ S ∧ ∃ w : (goodGraph G p).Walk v t, w.length ≤ D)
    (hcost : (localDefects G T q).card < beta G) :
    ∃ a ∈ S, ∃ b ∈ S,
      ∃ w : (avoid (goodGraph G p) (localDefects G T q)).Walk a b,
        w.length ≤ (2 * D + 1) * (S.card + 2 * (localDefects G T q).card + 1) ∧
        phase p q a ≠ phase p q b := by
  have hbad : ∃ a ∈ S, ∃ b ∈ S,
      (avoid (goodGraph G p) (localDefects G T q)).Reachable a b ∧
        phase p q a ≠ phase p q b := by
    by_contra! hc
    exact (Nat.not_le_of_lt hcost) (beta_le_of_consistent G p q S T hST hdef hc)
  obtain ⟨a,ha,b,hb,hab,hne⟩ := hbad
  obtain ⟨w,hw⟩ := short_walk_after_failures (goodGraph G p) S D cover
    (localDefects G T q) hab
  exact ⟨a,ha,b,hb,w,hw,hne⟩

lemma defect_on_walk (H : SimpleGraph V) (p q : V → Bool)
    (hp : ∀ ⦃x y⦄, H.Adj x y → p x ≠ p y)
    {a b : V} (w : H.Walk a b) (hne : phase p q a ≠ phase p q b) :
    ∃ x ∈ w.support, ∃ y ∈ w.support, H.Adj x y ∧ q x = q y := by
  induction w with
  | nil => exact False.elim (hne rfl)
  | @cons a c b h w ih =>
    by_cases hq : q a = q c
    · exact ⟨a, by simp, c, by simp [w.start_mem_support], h, hq⟩
    · have he : phase p q a = phase p q c := phase_eq_of_ne (hp h) hq
      obtain ⟨x,hx,y,hy,hxy,heq⟩ := ih (fun hh => hne (he.trans hh))
      exact ⟨x, by simp [hx], y, by simp [hy], hxy, heq⟩

/-- Adding every vertex of an obstruction path forces a genuinely new ordered
defect for every coloring agreeing with the old one on the old vertices. -/
lemma obstruction_strict {G : SimpleGraph V} {p q r : V → Bool}
    {S T U : Finset V} (hST : S ⊆ T) (hTU : T ⊆ U)
    (heq : ∀ v ∈ T, q v = r v)
    {a b : V} (ha : a ∈ S) (hb : b ∈ S)
    (w : (avoid (goodGraph G p) (localDefects G T q)).Walk a b)
    (hw : ∀ v ∈ w.support, v ∈ U) (hne : phase p q a ≠ phase p q b) :
    (localDefects G T q).card < (localDefects G U r).card := by
  have hne' : phase p r a ≠ phase p r b := by
    simpa only [phase, ← heq a (hST ha), ← heq b (hST hb)] using hne
  obtain ⟨x,hx,y,hy,hxy,hr⟩ := defect_on_walk
    (avoid (goodGraph G p) (localDefects G T q)) p r (fun {_ _} h => h.1.2) w hne'
  have hnew : (x,y) ∈ localDefects G U r :=
    (mem_localDefects G U r x y).mpr ⟨hw x hx,hw y hy,hxy.1.1,hr⟩
  have hold : (x,y) ∉ localDefects G T q := hxy.2.1
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr
    ⟨localDefects_mono hTU heq, fun he => hold (he ▸ hnew)⟩

end Kernel
end E74
