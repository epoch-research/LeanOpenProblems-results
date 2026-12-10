import FormalConjecturesUtil
import Submission.Erdos571Route

/-! Greedy construction of a finite labelled tree with alternating reservoirs,
followed by replacement of its terminal edges by disjoint rich routes. -/

namespace Erdos571.HeavyScaffold

open SimpleGraph Finset

private theorem treeGreedy {I V : Type*} [Fintype I] (G : SimpleGraph V)
    (root : I) (parent : I → I) (level : I → ℕ)
    (hparent : ∀ i, i ≠ root → level (parent i) < level i)
    (avail : I → Set V) (bad : Finset V) (M : ℕ)
    (hroot : ∃ u ∈ avail root, u ∉ bad)
    (hsize : Fintype.card I + bad.card ≤ M)
    (hext : ∀ i, i ≠ root → ∀ u ∈ avail (parent i), ∀ s : Finset V, s.card ≤ M →
      ∃ v ∈ avail i, v ∉ s ∧ G.Adj u v) :
    ∃ f : I ↪ V, (∀ i, f i ∈ avail i ∧ f i ∉ bad) ∧
      ∀ i, i ≠ root → G.Adj (f (parent i)) (f i) := by
  classical
  obtain ⟨u,hu,hub⟩ := hroot
  let Good (s : Finset I) : Prop := root ∈ s ∧ ∃ f : I → V,
    Set.InjOn f (s : Set I) ∧ (∀ i ∈ s, f i ∈ avail i ∧ f i ∉ bad) ∧
    ∀ i ∈ s, i ≠ root → parent i ∈ s ∧ G.Adj (f (parent i)) (f i)
  have hg0 : Good {root} := by
    refine ⟨by simp, fun _ => u, ?_, ?_, ?_⟩
    · simp
    · simpa using And.intro hu hub
    · simp
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image (Finset.univ.filter Good) Finset.card
    (show (Finset.univ.filter Good).Nonempty from ⟨{root}, by simpa⟩)
  have hg : Good s := by simpa using hs
  obtain ⟨hr,f,hf,ha,hp⟩ := hg
  have hfull : s = univ := by
    by_contra hn
    have hn' : (univ \ s).Nonempty := by
      rw [sdiff_nonempty]
      simpa using hn
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (univ \ s) level hn'
    have hni : i ∉ s := by simpa using hi
    have hne : i ≠ root := fun hi => hni (hi ▸ hr)
    have hpi : parent i ∈ s := by
      by_contra h
      exact (hparent _ hne).not_ge (hmin _ (by simpa using h))
    have hsz : (s.image f ∪ bad).card ≤ M :=
      (card_union_le ..).trans ((Nat.add_le_add_right (card_image_le.trans (card_le_univ _)) _).trans hsize)
    obtain ⟨v,hv,hvb,hva⟩ := hext i hne (f (parent i)) (ha _ hpi).1 _ hsz
    have hvbad : v ∉ bad := fun h => hvb (mem_union_right _ h)
    have hvs : ∀ t ∈ s, f t ≠ v := fun t ht hv => hvb <| mem_union_left _ <| hv ▸ mem_image_of_mem f ht
    have hpi' : parent i ≠ i := fun e => hni (e ▸ hpi)
    have hg' : Good (insert i s) := by
      refine ⟨mem_insert_of_mem hr, Function.update f i v, ?_, ?_, ?_⟩
      · rintro t ht z hz he
        change t ∈ insert i s at ht
        change z ∈ insert i s at hz
        rcases mem_insert.mp ht with htt | ht <;> rcases mem_insert.mp hz with h | hz
        · exact htt.trans h.symm
        · subst t
          have hzi : z ≠ i := fun e => hni (e ▸ hz)
          simp [Function.update_of_ne hzi] at he
          exact ((hvs _ hz) he.symm).elim
        · subst z
          have hti : t ≠ i := fun e => hni (e ▸ ht)
          simp [Function.update_of_ne hti] at he
          exact ((hvs _ ht) he).elim
        · have hti : t ≠ i := fun e => hni (e ▸ ht)
          have hzi : z ≠ i := fun e => hni (e ▸ hz)
          exact hf ht hz (by simpa [Function.update_of_ne hti, Function.update_of_ne hzi] using he)
      · intro t ht
        rcases mem_insert.mp ht with rfl | ht
        · simp [hv, hvbad]
        · have hti : t ≠ i := fun e => hni (e ▸ ht)
          simpa [Function.update_of_ne hti] using ha t ht
      · intro t ht htroot
        rcases mem_insert.mp ht with rfl | ht
        · exact ⟨mem_insert_of_mem hpi, by simpa [Function.update_of_ne hpi'] using hva⟩
        · obtain ⟨hpt,had⟩ := hp t ht htroot
          have hti : t ≠ i := fun e => hni (e ▸ ht)
          have hpti : parent t ≠ i := fun e => hni (e ▸ hpt)
          exact ⟨mem_insert_of_mem hpt, by simpa [Function.update_of_ne hti, Function.update_of_ne hpti] using had⟩
    have hle := hmax _ (show insert i s ∈ univ.filter Good from by simpa)
    rw [card_insert_of_notMem hni] at hle
    omega
  subst s
  refine ⟨⟨f, fun t z he => hf (mem_univ _) (mem_univ _) he⟩, ?_, ?_⟩
  · exact fun i => ha i (mem_univ i)
  · exact fun i h => (hp i (mem_univ i) h).2

/-- Choose one object for each label, when objects carry a fixed finite list of
vertices which can be chosen outside any bounded forbidden set. -/
private theorem freshObjects {E T V P : Type*} [Fintype E] [Fintype T]
    (valid : E → P → Prop) (key : P → T ↪ V) (bad : Finset V) (M : ℕ)
    (hM : Fintype.card E * Fintype.card T + bad.card ≤ M)
    (fresh : ∀ e, ∀ s : Finset V, s.card ≤ M → ∃ p : P, valid e p ∧ ∀ t, key p t ∉ s) :
    ∃ p : E → P, (∀ e, valid e (p e)) ∧ (∀ e t, key (p e) t ∉ bad) ∧
      Function.Injective (fun et : E × T => key (p et.1) et.2) := by
  classical
  let Good (s : Finset E) := ∃ p : E → P, (∀ e ∈ s, valid e (p e)) ∧
    (∀ e ∈ s, ∀ t, key (p e) t ∉ bad) ∧
    ∀ a ∈ s, ∀ b ∈ s, ∀ i j : T, key (p a) i = key (p b) j → a = b ∧ i = j
  suffices hh : Good univ by
    obtain ⟨p,hv,hn,hij⟩ := hh
    refine ⟨p, fun e => hv _ (mem_univ e), fun e => hn _ (mem_univ e), ?_⟩
    rintro ⟨a,i⟩ ⟨b,j⟩ h
    obtain ⟨rfl,rfl⟩ := hij a (mem_univ _) b (mem_univ _) i j h
    rfl
  generalize e0 : (univ : Finset E) = s
  clear e0
  induction s using Finset.induction_on with
  | empty => exact ⟨fun e => Classical.choose <| fresh e ∅ (by simp), by simp, by simp, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨p,hv,hn,hij⟩ := ih
    let banned := ((s ×ˢ (univ : Finset T)).image fun et : E × T => key (p et.1) et.2) ∪ bad
    have hsz : banned.card ≤ M := by
      refine (card_union_le ..).trans <| (Nat.add_le_add_right card_image_le _).trans ?_
      simp only [card_product, card_univ]
      exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ (card_le_univ s)) _).trans hM
    obtain ⟨p',hv',hn'⟩ := fresh a banned hsz
    have disj : ∀ b ∈ s, ∀ i j, key p' i ≠ key (p b) j := by
      intro b hb i j h
      apply hn' i
      exact mem_union_left _ (mem_image.mpr ⟨(b,j), by simpa using hb, h.symm⟩)
    refine ⟨Function.update p a p', ?_, ?_, ?_⟩
    · intro b hb
      rcases mem_insert.mp hb with rfl | hb
      · simpa using hv'
      · have hba : b ≠ a := fun e => ha (e ▸ hb)
        simpa [Function.update_of_ne hba] using hv _ hb
    · intro b hb i
      rcases mem_insert.mp hb with rfl | hb
      · simp only [Function.update_self]
        exact fun h => hn' i (mem_union_right _ h)
      · have hba : b ≠ a := fun e => ha (e ▸ hb)
        simpa [Function.update_of_ne hba] using hn _ hb i
    · intro b hb c hc i j h
      rcases mem_insert.mp hb with hb | hb <;> rcases mem_insert.mp hc with hc | hc
      · subst b; subst c
        exact ⟨rfl,(key p').injective (by simpa using h)⟩
      · subst b
        have hca : c ≠ a := fun e => ha (e ▸ hc)
        exact (disj c hc _ _ <| by simpa [Function.update_of_ne hca] using h).elim
      · subst c
        have hba : b ≠ a := fun e => ha (e ▸ hb)
        exact (disj b hb _ _ <| by simpa [Function.update_of_ne hba] using h.symm).elim
      · have hba : b ≠ a := fun e => ha (e ▸ hb)
        have hca : c ≠ a := fun e => ha (e ▸ hc)
        exact hij _ hb _ hc _ _ <| by simpa [Function.update_of_ne hca, Function.update_of_ne hba] using h

/-- Index set for the right apex, its branch vertices and their private tails. -/
private abbrev SId (h l : ℕ) := Unit ⊕ Fin h ⊕ (Fin h × Fin h) × Fin l
private def root {h l : ℕ} : SId h l := .inl ()
private def tip {h l : ℕ} (b : Fin h) : SId h l := .inr (.inl b)
private def tailp {h l : ℕ} (a b : Fin h) (i : Fin l) : SId h l := .inr (.inr ((a,b),i))
private def node {h l : ℕ} (a b : Fin h) (i : ℕ) (hi : i ≤ l) : SId h l :=
  if h0 : i = 0 then tip b else tailp a b ⟨i-1, by omega⟩
private def level {h l : ℕ} : SId h l → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr (_,i)) => i.val + 2
private def par {h l : ℕ} : SId h l → SId h l
  | .inl _ => root
  | .inr (.inl _) => root
  | .inr (.inr ((a,b),i)) => node a b i.val (Nat.le_of_lt i.isLt)
@[simp] private theorem level_node {h l : ℕ} {a b : Fin h} {i : ℕ} (hi : i ≤ l) :
    level (node a b i hi) = i+1 := by
  unfold node; split
  · subst i; rfl
  · change (i-1)+2 = _; omega
private theorem par_level {h l : ℕ} (v : SId h l) (hv : v ≠ root) :
    level (par v) + 1 = level v := by
  rcases v with u | b | ⟨⟨a,b⟩,i⟩
  · exact (hv rfl).elim
  · rfl
  · change level (node a b i.val (Nat.le_of_lt i.isLt)) + 1 = i.val + 2
    rw [level_node]

/-- A common bound on the vertices to avoid both in the scaffold and when the
rich initial sections of its routes are chosen. -/
def bound (h k : ℕ) : ℕ := 4 * (h+1)^2 * (k+2)

private theorem card_SId {h l : ℕ} : Fintype.card (SId h l) = 1 + h + h*h*l := by
  simp [SId]; omega

private theorem bound' (h k j l : ℕ) (he : k=j+l) :
    h*h*(j-1) + (Fintype.card (SId h l) + h + 1) ≤ bound h k := by
  rw [card_SId, bound, he]
  have hle := Nat.mul_le_mul_left (h*h) (Nat.sub_le j 1)
  nlinarith

/-- Embed the labelled right-hand tree. All terminal ports end in `Z`. -/
private theorem scaffold {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h k j l : ℕ) (he : k=j+l) (Y Z : Finset V) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (dnY : ∀ y∈Y, bound h k ≤ (Z.filter (G.Adj y)).card)
    (dnZ : ∀ z∈Z, bound h k ≤ (Y.filter (G.Adj z)).card) :
    ∃ f : SId h l ↪ V,
      (∀ a b : Fin h, f (node a b l (le_refl l)) ∈ Z) ∧
      (∀ t, f t ∈ Y ∨ f t ∈ Z) ∧ ∀ i, i ≠ root → G.Adj (f (par i)) (f i) := by
  classical
  let avail (i : SId h l) : Set V := if level i % 2 = (l+1)%2 then (Z : Set V) else (Y : Set V)
  have hroot : ∃ u ∈ avail root, u ∉ (∅ : Finset V) := by
    unfold avail; split <;> simpa using ‹_›
  have hsize : Fintype.card (SId h l) + (∅ : Finset V).card ≤ bound h k := by
    have hh := bound' h k j l he
    simp only [card_empty, Nat.add_zero]; omega
  have hext : ∀ i : SId h l, i ≠ root → ∀ u ∈ avail (par i), ∀ s : Finset V, s.card ≤ bound h k - 1 →
      ∃ v ∈ avail i, v ∉ s ∧ G.Adj u v := by
    intro i hi u hu s hs
    have hg := par_level i hi
    have hpos : 0 < bound h k := by dsimp [bound]; positivity
    have hh {X : Finset V} (hn : bound h k ≤ (X.filter (G.Adj u)).card) :
        ∃ v ∈ X, v ∉ s ∧ G.Adj u v := by
      have lt : s.card < (X.filter (G.Adj u)).card := by omega
      obtain ⟨v,hv,hnv⟩ := exists_mem_notMem_of_card_lt_card lt
      exact ⟨v,(mem_filter.mp hv).1,hnv,(mem_filter.mp hv).2⟩
    dsimp only [avail] at hu ⊢
    split at hu <;> split <;> (first | omega | exact hh (dnY _ hu) | exact hh (dnZ _ hu))
  obtain ⟨f,hf,hpar⟩ := treeGreedy G (root : SId h l) par level (fun i hi => by have := par_level i hi; omega)
    avail ∅ (bound h k - 1) hroot (by have := bound' h k j l he; simp only [card_empty, Nat.add_zero]; omega) hext
  refine ⟨f, fun a b => by simpa [avail] using (hf (node a b l (le_refl l))).1,
    fun t => ?_, hpar⟩
  have h' := (hf t).1
  unfold avail at h'; split at h' <;> tauto

private def sumLab {A B V : Type*} (f : A ↪ V) (g : B ↪ V)
    (h : ∀ a b, f a ≠ g b) : A ⊕ B ↪ V where
  toFun := Sum.elim f g
  inj' := by
    rintro (a|b) (c|d) hl <;> simp only [Sum.elim_inl,Sum.elim_inr] at hl
    · exact congrArg Sum.inl (f.injective hl)
    · exact (h a d hl).elim
    · exact (h c b hl.symm).elim
    · exact congrArg Sum.inr (g.injective hl)

private abbrev Data (h m l : ℕ) := (Unit ⊕ Fin h) ⊕ SId h l ⊕ (Fin h × Fin h) × Fin m
private abbrev External (h m l : ℕ) := Route.Slot (Fin h ⊕ Fin h) (Fin h × Fin h) (m+l)
private def tagFun {h m l : ℕ} : External h m l → Data h m l
  | .inl false => .inl (.inl ())
  | .inl true => .inr (.inl root)
  | .inr (.inl (.inl a)) => .inl (.inr a)
  | .inr (.inl (.inr b)) => .inr (.inl (tip b))
  | .inr (.inr ((a,b),i)) => if hi : i.val < m then .inr (.inr ((a,b), ⟨i,hi⟩))
    else .inr (.inl (tailp a b ⟨m+l-1-i.val, by have := i.isLt; omega⟩))

private def tag {h m l : ℕ} : External h m l ↪ Data h m l where
  toFun := tagFun
  inj' := by
    rintro (a|a|⟨⟨a,b⟩,i⟩) (c|c|⟨⟨c,d⟩,j⟩)
    all_goals first | cases a <;> cases c | cases a | cases c | skip
    all_goals simp only [tagFun, Sum.inl.injEq, Sum.inr.injEq, Sum.inl_ne_inr,
      Sum.inr_ne_inl, Prod.mk.injEq, root, tip, tailp,
      not_false_eq_true, imp_self, and_self, true_and, false_implies, reduceCtorEq] <;>
      (repeat' split) <;> simp_all (config := { decide := true }) [tip,root,tailp, Fin.ext_iff] <;> try omega

private def inside (m : ℕ) : Fin m ↪ Fin (m+2) where
  toFun := fun t => ⟨t.val+1,by have := t.isLt; omega⟩
  inj' := fun a b hab => Fin.ext <| by have := congrArg Fin.val hab; simpa using this

private def leftEdge {h : ℕ} (e : Fin h × Fin h) : Fin h ⊕ Fin h := .inl e.1
private def rightEdge {h : ℕ} (e : Fin h × Fin h) : Fin h ⊕ Fin h := .inr e.2

/-- The two ends and the interior of the universal route operator.
Use only its interface, not a particular labelling of edges in the old graph. -/
private theorem pt_zero {A E : Type*} (s d : E → A) (t : ℕ) (e : E) :
    Route.pt s d t e 0 = .inr (.inl (s e)) := by simp [Route.pt]
private theorem pt_last {A E : Type*} (s d : E → A) (t : ℕ) (e : E) :
    Route.pt s d t e (Fin.last (t+1)) = .inr (.inl (d e)) := by
  change Fin.lastCases (.inr (.inl (d e))) (fun l => .inr (.inr (e,l))) (Fin.last t) = (Sum.inr (Sum.inl (d e)) : Route.Slot A E t)
  simp
private theorem pt_inside {A E : Type*} (s d : E → A) (t : ℕ) (e : E) (i : Fin t) :
    Route.pt s d t e (inside t i) = .inr (.inr (e,i)) := by
  change Route.pt s d t e i.castSucc.succ = _
  simp [Route.pt]

private theorem node_zero {h l : ℕ} (a b : Fin h) (hz : 0 ≤ l) : node a b 0 hz = tip b := by simp [node]
private theorem par_node_succ {h l : ℕ} (a b : Fin h) (i : ℕ) (hi : i+1 ≤ l) :
    par (node a b (i+1) hi) = node a b i (by omega) := by simp [node, par, tailp]
private theorem node_succ_ne {h l : ℕ} (a b : Fin h) (i : ℕ) (hi : i+1 ≤ l) :
    node a b (i+1) hi ≠ root := by simp [node,tailp,root]

/-- Use all the rich links, after the right-hand tree has been embedded. -/
private theorem complete {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (h m l : ℕ) (x : V) (W : Fin h ↪ V) (hW : ∀ a, G.Adj x (W a))
    (f : SId h l ↪ V) (hfx : ∀ t, f t ≠ x) (hfW : ∀ t a, f t ≠ W a)
    (hfpar : ∀ i, i ≠ root → G.Adj (f (par i)) (f i))
    (hfresh : ∀ a b : Fin h, ∀ B : Finset V, B.card ≤ bound h (m+1+l) →
      ∃ p : Fin (m+2) ↪ V, p 0 = W a ∧ p (Fin.last (m+1)) = f (node a b l (le_refl l)) ∧
      (∀ i : Fin (m+1), G.Adj (p i.castSucc) (p i.succ)) ∧
      ∀ i : Fin (m+2), 0 < i.val → i.val < m+1 → p i ∉ B) :
    Nonempty (Route.Layout G (Sum.elim (fun _ : Fin h => false) (fun _ : Fin h => true))
      leftEdge rightEdge (m+l)) := by
  classical
  let E := Fin h × Fin h
  let Valid (e : E) (p : Fin (m+2) ↪ V) := p 0 = W e.1 ∧
    p (Fin.last (m+1)) = f (node e.1 e.2 l (le_refl l)) ∧ ∀ i : Fin (m+1), G.Adj (p i.castSucc) (p i.succ)
  let up : Unit ↪ V := ⟨fun _ => x, fun _ _ _ => Subsingleton.elim ..⟩
  let leftLab := sumLab up W (fun _ a => (hW a).ne)
  let baseLab := sumLab leftLab f (by
    rintro (u | a) t
    · exact (hfx t).symm
    · exact (hfW t a).symm)
  let bad := univ.image baseLab
  have hsz : Fintype.card E * Fintype.card (Fin m) + bad.card ≤ bound h (m+1+l) := by
    refine (Nat.add_le_add_left (card_image_le.trans (le_of_eq card_univ)) _).trans ?_
    have hh := bound' h (m+1+l) (m+1) l rfl
    simpa [E,Fintype.card_sum, SId, Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hh
  let Key (p : Fin (m+2) ↪ V) := (inside m).trans p
  have fresh : ∀ e : E, ∀ s : Finset V, s.card ≤ bound h (m+1+l) →
      ∃ p : Fin (m+2) ↪ V, Valid e p ∧ ∀ t, Key p t ∉ s := by
    intro e s hs
    obtain ⟨p,hp0,hpl,hstep,hf⟩ := hfresh e.1 e.2 s hs
    refine ⟨p,⟨hp0,hpl,hstep⟩,fun t => hf (inside m t) ?_ ?_⟩
    · exact Nat.succ_pos _
    · change t.val+1 < m+1; omega
  obtain ⟨p,hp,havoid,hinj⟩ := freshObjects Valid Key bad (bound h (m+1+l)) hsz fresh
  let innerLab : E × Fin m ↪ V := ⟨_,hinj⟩
  let full0 := sumLab baseLab innerLab (by
    intro t ei ht
    exact havoid ei.1 ei.2 <| ht ▸ mem_image_of_mem baseLab (mem_univ t))
  let full : Data h m l ↪ V := (Equiv.sumAssoc _ _ _).symm.toEmbedding.trans full0
  let lab := tag.trans full
  have hread (e : E) (i : Fin (m+l+2)) :
      lab (Route.pt leftEdge rightEdge (m+l) e i) =
        if hi : i.val ≤ m then p e ⟨i.val,by omega⟩ else
          f (node e.1 e.2 (m+l+1-i.val) (by omega)) := by
    by_cases hi0 : i.val = 0
    · have h0 : i = 0 := Fin.ext hi0
      subst i
      rw [pt_zero]
      change W e.1 = _
      simpa using (hp e).1.symm
    by_cases hil : i.val = m+l+1
    · have hl : i = Fin.last (m+l+1) := Fin.ext hil
      subst i
      rw [pt_last]
      change f (tip e.2) = _
      simp [Fin.val_last,Nat.not_le, node]
    have hit : i.val-1 < m+l := by omega
    let t : Fin (m+l) := ⟨i.val-1, hit⟩
    have ht : inside (m+l) t = i := Fin.ext (by change (i.val-1)+1=i.val; omega)
    rw [← ht, pt_inside]
    change full (if hi : t.val < m then _ else _) = _
    by_cases hi : t.val < m
    · rw [dif_pos hi, dif_pos (show (inside (m+l) t).val ≤ m by change t.val+1 ≤ m; omega)]
      rfl
    · rw [dif_neg hi,dif_neg (show ¬ (inside (m+l) t).val ≤ m by change ¬ t.val+1 ≤ m; omega)]
      have hh : 0 < m+l+1-(inside (m+l) t).val := by change 0 < m+l+1-(t.val+1); have := t.isLt; omega
      simp only [node, dif_neg (Nat.ne_of_gt hh)]
      change f (tailp e.1 e.2 _) = f (tailp e.1 e.2 _)
      congr 2
      apply Fin.ext
      change m+l-1-t.val = m+l+1-(t.val+1)-1
      omega
  refine ⟨{ lab := lab, spoke := ?_, step := ?_ }⟩
  · rintro (a|b)
    · exact hW a
    · exact hfpar (tip b) (by simp [tip, root])
  · intro e i
    rw [hread,hread]
    change G.Adj (if h : i.val ≤ m then _ else _) (if h : i.val+1 ≤ m then _ else _)
    by_cases hlt : i.val < m
    · rw [dif_pos (Nat.le_of_lt hlt), dif_pos (by omega : i.val+1 ≤ m)]
      exact (hp e).2.2 ⟨i.val,by omega⟩
    by_cases heq : i.val = m
    · rw [dif_pos (by omega : i.val ≤ m), dif_neg (by omega : ¬ i.val+1 ≤ m)]
      have hd : m+l+1-(i.val+1)=l := by omega
      have hlast : (p e) (Fin.last m).succ = f (node e.1 e.2 l (le_refl l)) := (hp e).2.1
      have had := (hp e).2.2 (Fin.last m)
      rw [hlast] at had
      have hh1 : (⟨i.castSucc.val, by simpa [heq] using (Nat.lt_succ_of_le (Nat.le_succ m))⟩ : Fin (m+2)) = (Fin.last m).castSucc := Fin.ext heq
      have hhc {s t : ℕ} (hs : s ≤ l) (ht : t ≤ l) (hst : s=t) : node e.1 e.2 s hs = node e.1 e.2 t ht := by subst t; rfl
      have hh2 := hhc (by rw [show m+l+1-i.succ.val = l from hd]) (le_refl l) (show m+l+1-i.succ.val = l from hd)
      rw [hh1,hh2]; exact had
    · rw [dif_neg (by omega : ¬i.val ≤ m), dif_neg (by omega : ¬ i.val+1 ≤ m)]
      let j := m+l+1-(i.val+1)
      have hij : m+l+1-i.val = j+1 := by dsimp [j]; omega
      have hjl : j+1 ≤ l := by omega
      have had := hfpar _ (node_succ_ne e.1 e.2 j hjl)
      rw [par_node_succ] at had
      convert had.symm using 2 <;> congr 2

/-- A scaffold of degree at least `bound h k` in opposite reservoirs `Y,Z`,
together with rich `j`-links from each left branch vertex to every port in `Z`,
contains the two-anchored `k`-subdivision of the complete `h` by `h` bipartite graph.
The first apex is `x`. No assumptions whatsoever about how the links meet one
another are needed: their interiors can be chosen in turn outside the occupied set. -/
theorem assemble {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (h k j : ℕ) (hj : 1 ≤ j) (hjk : j ≤ k)
    (x : V) (W : Fin h ↪ V) (hW : ∀ a, G.Adj x (W a))
    (Y Z : Finset V) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hYF : Disjoint Y (insert x (univ.image W))) (hZF : Disjoint Z (insert x (univ.image W)))
    (dnY : ∀ y∈Y, bound h k ≤ (Z.filter (G.Adj y)).card)
    (dnZ : ∀ z∈Z, bound h k ≤ (Y.filter (G.Adj z)).card)
    (hlinks : ∀ a : Fin h, ∀ z∈Z, ∀ B : Finset V, B.card ≤ bound h k →
      ∃ p : Fin (j+1) ↪ V, p 0 = W a ∧ p (Fin.last j) = z ∧
      (∀ i : Fin j, G.Adj (p i.castSucc) (p i.succ)) ∧
      ∀ i : Fin (j+1), 0 < i.val → i.val < j → p i ∉ B) :
    Nonempty (Route.Layout G (Sum.elim (fun _ : Fin h => false) (fun _ : Fin h => true))
      (fun e : Fin h × Fin h => Sum.inl e.1) (fun e => Sum.inr e.2) (k-1)) := by
  cases j with
  | zero => omega
  | succ m =>
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hjk
    obtain ⟨f,hport,hreg,hpar⟩ := scaffold G h (m+1+l) (m+1) l rfl Y Z hY hZ dnY dnZ
    have hfF t : f t ∉ insert x (univ.image W) := by
      rcases hreg t with hy | hz
      · exact disjoint_left.mp hYF hy
      · exact disjoint_left.mp hZF hz
    have hfx t : f t ≠ x := fun he => hfF t (mem_insert.mpr (.inl he))
    have hfW t a : f t ≠ W a := by
      intro he
      exact hfF t (mem_insert.mpr (.inr <| he ▸ mem_image_of_mem W (mem_univ a)))
    have hh := complete G h m l x W hW f hfx hfW hpar
      (fun a b => hlinks a (f (node a b l (le_refl l))) (hport a b))
    convert hh using 1 <;> congr 2 <;> omega

end Erdos571.HeavyScaffold
