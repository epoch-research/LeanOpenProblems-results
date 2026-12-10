import Submission.Erdos571Route
import Submission.Erdos571Orient
import Submission.LightProjection

/-! # Lifting the bipartite link of internally separated paths

After selecting the two anchors, their colored neighborhoods support a bipartite
simple graph. Each link-edge represents its own route, with all interiors disjoint
from both sides and from one another. Thus an appropriately oriented copy in the
link graph gives the desired layout in the original graph.
-/

namespace Erdos571.GraphLift

open SimpleGraph Function Erdos571.Route

/-- Graph supported by the labelled pairs. -/
def link {A B P : Type*} (l : P → A) (r : P → B) : SimpleGraph (A ⊕ B) where
  Adj x y := match x,y with
    | .inl a, .inr b | .inr b, .inl a => ∃ p, l p = a ∧ r p = b
    | _, _ => False
  symm := ⟨by intro x y h; cases x <;> cases y <;> exact h⟩
  loopless := ⟨by intro v; cases v <;> simp⟩

/-- The two sides of a tagged sum. -/
def side {A B : Type*} : A ⊕ B → Bool := Sum.elim (fun _ ↦ false) (fun _ ↦ true)

@[simp] theorem side_inl {A B : Type*} (a : A) : side (.inl a : A ⊕ B) = false := rfl
@[simp] theorem side_inr {A B : Type*} (b : B) : side (.inr b : A ⊕ B) = true := rfl

theorem side_proper {A B P : Type*} (l : P → A) (r : P → B) {x y : A ⊕ B}
    (h : (link l r).Adj x y) : side x ≠ side y := by
  cases x <;> cases y <;> first | exact h.elim | simp

/-- Distinct pairs supply different unordered edges. -/
theorem card_paths_le_edges {A B P : Type*} [Fintype A] [Fintype B] [Fintype P]
    (l : P → A) (r : P → B) (h : Injective fun p ↦ (l p, r p))
    [DecidableRel (link l r).Adj] : Fintype.card P ≤ (link l r).edgeFinset.card := by
  classical
  let f : P → (link l r).edgeFinset := fun p ↦
    ⟨s(.inl (l p), .inr (r p)), SimpleGraph.mem_edgeFinset.mpr
      ((link l r).mem_edgeSet.mpr (show (link l r).Adj (.inl (l p)) (.inr (r p)) from
        ⟨p,rfl,rfl⟩))⟩
  have hf : Injective f := by
    intro p q hpq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val hpq) with ⟨ha,hb⟩|⟨_,_⟩
    · exact h (Prod.ext (Sum.inl.inj ha) (Sum.inr.inj hb))
    · contradiction
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hf

/-- Positions of branches within the entire sandwich `x, u, ..., v, y`, in which
there are `t` interior labels between the two branches. -/
def lp (t : ℕ) : Fin (t+4) := ⟨1, by omega⟩
def rp (t : ℕ) : Fin (t+4) := ⟨t+2, by omega⟩
def innerPos {t : ℕ} (i : Fin t) : Fin (t+4) := ⟨i.val+2, by omega⟩
def shifted {t : ℕ} (i : Fin (t+2)) : Fin (t+4) := ⟨i.val+1, by omega⟩

/-- Labels of a single color inside the neighborhood of an anchor. -/
abbrev Cloud {X : Type*} {t : ℕ} (G : SimpleGraph X) (χ : X → Fin (t+4))
    (x : X) (i : Fin (t+4)) := {v : X // G.Adj x v ∧ χ v = i}

theorem card_cloud_le {X : Type*} {t : ℕ} [Fintype X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (χ : X → Fin (t+4)) (x : X) (i : Fin (t+4)) :
    Fintype.card (Cloud G χ x i) ≤ G.degree x := by
  classical
  let f : Cloud G χ x i → G.neighborSet x := fun a ↦ ⟨a.1, a.2.1⟩
  have hf : Injective f := by
    intro a b hab; exact Subtype.ext (congrArg (fun q : G.neighborSet x ↦ q.val) hab)
  exact (Fintype.card_le_of_injective _ hf).trans_eq (G.card_neighborSet_eq_degree x)

private def pos {A B P : Type*} {t : ℕ} : Slot (A ⊕ B) P t → Fin (t+4)
  | .inl false => 0
  | .inl true => Fin.last (t+3)
  | .inr (.inl (.inl _)) => lp t
  | .inr (.inl (.inr _)) => rp t
  | .inr (.inr (_,i)) => innerPos i

private def label {X A B P : Type*} {t : ℕ} (x y : X) (a : A → X) (b : B → X)
    (w : P → Fin (t+4) → X) : Slot (A ⊕ B) P t → X
  | .inl false => x
  | .inl true => y
  | .inr (.inl (.inl u)) => a u
  | .inr (.inl (.inr v)) => b v
  | .inr (.inr (p,i)) => w p (innerPos i)

private theorem inj_label {X A B P : Type*} {t : ℕ} (x y : X) (a : A ↪ X) (b : B ↪ X)
    (w : P → Fin (t+4) → X) (hin : ∀ i : Fin t, Injective fun p ↦ w p (innerPos i))
    (χ : X → Fin (t+4)) (hc : ∀ s, χ (label x y a b w s) = pos s) : Injective (label x y a b w) := by
  intro i j h
  have hij := (hc i).symm.trans ((congrArg χ h).trans (hc j))
  have hv := congrArg Fin.val hij
  rcases i with (_|_)|((sa|sb)|⟨p,i⟩) <;> rcases j with (_|_)|((ta|tb)|⟨q,j⟩) <;>
    simp only [label] at h <;> simp only [pos, lp, rp, innerPos, Fin.val_zero, Fin.val_last] at hv
  all_goals first | rfl | omega | simpa using a.injective h | simpa using b.injective h | skip
  have hval : i = j := Fin.ext (by omega)
  subst j
  have hpq := hin i h
  simp [hpq]

/-- With branch positions and the two apices assigned different colors, disjointness of
all interiors is exactly the per-position injectivity property of the path selection. -/
noncomputable def linkLayout {X P : Type*} {t : ℕ} (G : SimpleGraph X) (x y : X)
    (χ : X → Fin (t+4)) (w : P → Fin (t+4) → X)
    (a : P → Cloud G χ x (lp t)) (b : P → Cloud G χ y (rp t))
    (ha : ∀ p, (a p).1 = w p (lp t)) (hb : ∀ p, (b p).1 = w p (rp t))
    (hx : χ x = 0) (hy : χ y = Fin.last _) (hw : ∀ p i, χ (w p i) = i)
    (hwalk : ∀ p (i : Fin (t+3)), G.Adj (w p i.castSucc) (w p i.succ))
    (hin : ∀ i : Fin t, Injective fun p ↦ w p (innerPos i)) :
    Layout G side (Sum.inl ∘ a) (Sum.inr ∘ b) t := by
  let A := Cloud G χ x (lp t)
  let B := Cloud G χ y (rp t)
  let av : A ↪ X := Embedding.subtype _
  let bv : B ↪ X := Embedding.subtype _
  let f := label x y av bv w
  have hχ : ∀ s, χ (f s) = pos s := by
    rintro ((_|_)|((l|r)|⟨p,i⟩))
    · exact hx
    · exact hy
    · exact l.2.2
    · exact r.2.2
    · exact hw _ _
  have hf : Injective f := inj_label x y av bv w hin χ hχ
  have hp : ∀ e i, f (pt (Sum.inl ∘ a) (Sum.inr ∘ b) t e i) = w e (shifted i) := by
    intro e i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact ha e
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · simp only [pt, Fin.cases_succ, Fin.lastCases_last]
        exact hb e
      · simp only [pt, Fin.cases_succ, Fin.lastCases_castSucc]
        rfl
  refine ⟨⟨f,hf⟩, ?_, ?_⟩
  · rintro (u|v)
    · exact u.2.1
    · exact v.2.1
  · intro e i
    change G.Adj (f _) (f _)
    rw [hp, hp]
    exact hwalk e ⟨i.val+1, by omega⟩

private def restrictLayout {X V E V' E' : Type*} {G : SimpleGraph X} {c : V → Bool}
    {s d : E → V} {t : ℕ} (L : Layout G c s d t) {c' : V' → Bool} {s' d' : E' → V'}
    (v : V' ↪ V) (e : E' ↪ E) (hc : ∀ u, c (v u) = c' u)
    (hs : ∀ i, s (e i) = v (s' i)) (hd : ∀ i, d (e i) = v (d' i)) :
    Layout G c' s' d' t := by
  let f : Slot V' E' t ↪ Slot V E t := (Function.Embedding.refl Bool).sumMap
    (v.sumMap (e.prodMap (Function.Embedding.refl _)))
  have hpt : ∀ i j, f (pt s' d' t i j) = pt s d t (e i) j := by
    intro i j
    refine Fin.cases ?_ (fun j => ?_) j
    · change Sum.inr (Sum.inl (v (s' i))) = _; rw [← hs]; rfl
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [pt, Fin.cases_succ, Fin.lastCases_last]
        change Sum.inr (Sum.inl (v (d' i))) = _; rw [hd]
      · simp only [pt, Fin.cases_succ, Fin.lastCases_castSucc]
        rfl
  refine ⟨f.trans L.lab, ?_, ?_⟩
  · intro u; change G.Adj (L.lab (.inl (c' u))) (L.lab (.inr (.inl (v u))))
    rw [← hc]; exact L.spoke _
  · intro i j; change G.Adj (L.lab (f _)) (L.lab (f _)); simpa only [hpt] using L.step (e i) j

private def reverseLayout {X V E : Type*} {G : SimpleGraph X} {c : V → Bool} {s d : E → V}
    {t : ℕ} (L : Layout G c s d t) : Layout G (fun u ↦ !(c u)) d s t := by
  let fl : Bool ↪ Bool := ⟨not, fun a b => by cases a <;> cases b <;> decide⟩
  let rv : Fin t ↪ Fin t := ⟨Fin.rev, Fin.rev_injective⟩
  let f : Slot V E t ↪ Slot V E t := fl.sumMap
    ((Function.Embedding.refl V).sumMap ((Function.Embedding.refl E).prodMap rv))
  have hpt : ∀ i j, f (pt d s t i j) = pt s d t i j.rev := by
    intro i j
    refine Fin.cases ?_ (fun j => ?_) j
    · rw [Fin.rev_zero, ← Fin.succ_last]
      simp only [pt, Fin.cases_zero, Fin.cases_succ, Fin.lastCases_last]
      rfl
    · refine Fin.lastCases ?_ (fun j => ?_) j
      · rw [Fin.succ_last, Fin.rev_last, ← Fin.succ_last]
        simp only [pt, Fin.cases_zero, Fin.cases_succ, Fin.lastCases_last]
        rfl
      · rw [Fin.rev_succ, Fin.rev_castSucc, ← Fin.succ_castSucc]
        simp only [pt, Fin.cases_succ, Fin.lastCases_castSucc]
        rfl
  refine ⟨f.trans L.lab, ?_, ?_⟩
  · intro v; change G.Adj (L.lab (.inl (!(!c v)))) (L.lab (.inr (.inl v)))
    simpa using L.spoke v
  · intro i j; change G.Adj (L.lab (f _)) (L.lab (f _)); rw [hpt,hpt,Fin.rev_succ,Fin.rev_castSucc]
    exact (L.step i j.rev).symm

private theorem ordered {A B P : Type*} {l : P → A} {r : P → B} {u v : A ⊕ B}
    (hadj : (link l r).Adj u v) (hu : side u = false) :
    ∃ p, Sum.inl (l p) = u ∧ Sum.inr (r p) = v := by
  cases u with
  | inr _ => contradiction
  | inl _ =>
    cases v with
    | inl _ => exact hadj.elim
    | inr _ => obtain ⟨p, hl, hr⟩ := hadj; exact ⟨p, congrArg _ hl, congrArg _ hr⟩

private theorem orientedCopyLayout {X A B V P E : Type*} {G : SimpleGraph X}
    {H : SimpleGraph V} {l : P → A} {r : P → B} (f : H.Copy (link l r))
    {c : V → Bool} {s d : E → V} {t : ℕ}
    (L : Layout G side (.inl ∘ l) (.inr ∘ r) t) (hc : ∀ v, side (f v) = c v)
    (hs : ∀ e, c (s e) = false) (he : ∀ e, H.Adj (s e) (d e))
    (hedge : Injective fun e ↦ (s e, d e)) : Nonempty (Layout G c s d t) := by
  classical
  have h : ∀ e, ∃ p, .inl (l p) = f (s e) ∧ .inr (r p) = f (d e) :=
    fun e ↦ ordered (f.toHom.map_rel (he e)) ((hc _).trans (hs e))
  choose p hp hq using h
  have hpq : Injective p := by
    intro e e' hee
    apply hedge
    refine Prod.ext (f.injective ?_) (f.injective ?_)
    · change f (s e) = f (s e'); rw [← hp,← hp,hee]
    · change f (d e) = f (d e'); rw [← hq,← hq,hee]
  exact ⟨restrictLayout L ⟨f, f.injective⟩ ⟨p, hpq⟩ hc hp hq⟩

/-- Connect the orientation returned by a copy in the link to the old orientation;
when the two sides are exchanged, reverse all the paths and exchange apices. -/
theorem copyLayout {X A B V P E : Type*} {G : SimpleGraph X} {H : SimpleGraph V}
    {l : P → A} {r : P → B} (f : H.Copy (link l r)) {c : V → Bool} {s d : E → V} {t : ℕ}
    (L : Layout G side (.inl ∘ l) (.inr ∘ r) t)
    (hflip : ∃ b : Bool, ∀ v, side (f v) = c v ^^ b)
    (hs : ∀ e, c (s e) = false) (hd : ∀ e, c (d e) = true)
    (he : ∀ e, H.Adj (s e) (d e)) (hedge : Injective fun e ↦ (s e,d e)) :
    Nonempty (Layout G c s d t) := by
  obtain ⟨b,hb⟩ := hflip
  cases b with
  | false => exact orientedCopyLayout f L (by simpa using hb) hs he hedge
  | true =>
    have hflip' : ∀ v, side (f v) = !(c v) := by
      intro v; specialize hb v; cases hs : side (f v) <;> cases hc : c v <;> simp_all
    have hd' : ∀ e, (!(c (d e))) = false := by simpa using hd
    have hedge' : Injective fun e ↦ (d e,s e) := by
      intro i j h
      exact hedge (Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    obtain ⟨J⟩ := orientedCopyLayout f L hflip' hd' (fun e ↦ (he e).symm) hedge'
    simpa using (show Nonempty (Layout G (fun v ↦ !(!(c v))) s d t) from ⟨reverseLayout J⟩)

/-- Under the no-layout hypothesis, the number of separated routes between fixed
anchors is bounded by the old extremal number on at most twice the maximum degree. -/
theorem routed_bound {V X E P : Type*} [Fintype X] (G : SimpleGraph X)
    [DecidableRel G.Adj] (H : SimpleGraph V) (c : V → Bool) (s d : E → V)
    (hc : ∀ ⦃u v⦄, H.Adj u v → c u ≠ c v) (hH : H.Preconnected)
    (hs : ∀ e, c (s e) = false) (hd : ∀ e, c (d e) = true)
    (he : ∀ e, H.Adj (s e) (d e)) (hedge : Injective fun e ↦ (s e,d e))
    (t D : ℕ) (hD : ∀ v, G.degree v ≤ D) {S : Finset P} {w : P → Fin (t+4) → X}
    (R : LightProjection.Routed (t+1) S w)
    (walk : ∀ p ∈ S, ∀ i : Fin (t+3), G.Adj (w p i.castSucc) (w p i.succ))
    (hn : ¬ Nonempty (Layout G c s d t)) : ∃ m ≤ 2*D, R.paths.card ≤ extremalNumber m H := by
  classical
  rcases R.paths.eq_empty_or_nonempty with hz | ⟨p₀, hp₀⟩
  · exact ⟨0, Nat.zero_le _, by simp [hz]⟩
  let x := R.leftAnchor
  let y := R.rightAnchor
  let χ := R.color
  let A := Cloud G χ x (lp t)
  let B := Cloud G χ y (rp t)
  let T := ↥R.paths
  let a (p : T) : A := ⟨w p (lp t), by
    have h := walk p (R.subset p.2) 0
    change G.Adj (w p (LightProjection.startPos (t+1))) (w p (lp t)) at h
    rw [R.start_eq p p.2] at h
    exact ⟨h, R.layered p p.2 _⟩⟩
  let b (p : T) : B := ⟨w p (rp t), by
    have h := (walk p (R.subset p.2) (Fin.last _)).symm
    change G.Adj (w p (LightProjection.endPos (t+1))) (w p (rp t)) at h
    rw [R.end_eq p p.2] at h
    exact ⟨h, R.layered p p.2 _⟩⟩
  have hcan : Injective fun p : T ↦ (a p,b p) := by
    intro p q hpq; apply Subtype.ext; apply R.pair_inj p.2 q.2
    exact Prod.ext (congrArg (fun z : A × B ↦ z.1.1) hpq) (congrArg (fun z : A × B ↦ z.2.1) hpq)
  let J := link a b
  have hfree : H.Free J := by
    rintro ⟨f⟩
    apply hn
    have hxa := R.layered p₀ hp₀ (LightProjection.startPos (t+1))
    rw [R.start_eq p₀ hp₀] at hxa
    have hya := R.layered p₀ hp₀ (LightProjection.endPos (t+1))
    rw [R.end_eq p₀ hp₀] at hya
    let L := linkLayout G x y χ (fun p : T ↦ w p) a b (fun _ ↦ rfl) (fun _ ↦ rfl)
      hxa hya (fun p ↦ R.layered p p.2) (fun p ↦ walk p (R.subset p.2)) (fun i p q hpq ↦
        Subtype.ext <| R.inner_inj (innerPos i) (by simp [innerPos]) (by simp [innerPos]) p.2 q.2 hpq)
    exact copyLayout f L (Orient.copy_eq_xor f hH hc (fun {_ _} h ↦ side_proper a b h)) hs hd he hedge
  refine ⟨Fintype.card (A ⊕ B), ?_, ?_⟩
  · rw [Fintype.card_sum, two_mul]
    exact Nat.add_le_add ((card_cloud_le G χ x _).trans (hD x)) ((card_cloud_le G χ y _).trans (hD y))
  · simpa only [T, Fintype.card_coe] using
      (card_paths_le_edges a b hcan).trans (card_edgeFinset_le_extremalNumber hfree)

end Erdos571.GraphLift
