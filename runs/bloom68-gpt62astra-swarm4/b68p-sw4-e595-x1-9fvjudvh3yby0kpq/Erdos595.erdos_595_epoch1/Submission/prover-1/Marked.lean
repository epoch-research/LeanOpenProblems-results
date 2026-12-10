import Submission.MasterDefs

/-!
# The marked shift graph and the master-subset Ramsey lemma

A mark is a fan of branches through a fixed level.  The master of a branch includes
all marks to which it belongs. When two branches occur together, all their shared
marks must be at the same (divergence) level. The mark need not single out a pair:
many branches of a fan can be tested with the very same level of the marked graph.
-/

namespace E595
open Set Function SimpleGraph

private theorem shift_pigeonhole (H : Type) [LinearOrder H] (d : H → H → Set ℕ)
    (h : ∀ f : H → Set (Set ℕ), ¬Injective f) : ∃ a b c, a < b ∧ b < c ∧ d a b = d b c := by
  classical
  by_contra hn
  let P : H → Set (Set ℕ) := fun i => {v | ∃ j < i, d j i = v}
  have ne {i j : H} (hij : i < j) : P i ≠ P j := by
    intro he
    have hj : d i j ∈ P j := ⟨i, hij, rfl⟩
    rw [← he] at hj
    obtain ⟨k, hk, heq⟩ := hj
    exact hn ⟨k, i, j, hk, hij, heq⟩
  exact h P fun i j he => by
    rcases lt_trichotomy i j with h | h | h
    · exact (ne h he).elim
    · exact h
    · exact (ne h he.symm).elim

/-- A large fiber with no injection to `ℕ`, without cardinal arithmetic. -/
private theorem find_big_fiber {P T : Type} (h : ∀ f : T → P × ℕ, ¬Injective f)
    (t : T → P) : ∃ p : P, Nonempty {r // t r = p} ∧
      ∀ g : {r // t r = p} → ℕ, ¬Injective g := by
  classical
  by_contra hn
  have emb (p : P) : ∃ g : {r // t r = p} → ℕ, Injective g := by
    by_cases ht : Nonempty {r // t r = p}
    · by_contra hbad
      exact hn ⟨p, ht, fun g hg => hbad ⟨g, hg⟩⟩
    · exact ⟨fun _ => 0, fun a => (ht ⟨a⟩).elim⟩
  choose g hg using emb
  let idx (p : P) (r : T) : ℕ := if h : t r = p then g p ⟨r,h⟩ else 0
  apply h (fun r => (t r, idx (t r) r))
  intro a b he
  have he' : t a = t b := congrArg Prod.fst he
  have hn' : idx (t a) a = idx (t b) b := congrArg Prod.snd he
  rw [he'] at hn'
  simp only [idx, dif_pos he', dif_pos rfl] at hn'
  exact congrArg Subtype.val (hg _ hn')

section Marked
variable {K T : Type} [LinearOrder K] [LinearOrder T] (D : ThickComb K T)
private abbrev Levels := K ×ₗ (K × Set D.Z)
private def left (u : Levels D) : K := (ofLex u).2.1
private def right (u : Levels D) : K := (ofLex u).1
private def label (u : Levels D) : Set D.Z := (ofLex u).2.2
private def lev (a b : K) (L : Set D.Z) : Levels D := toLex (b, a, L)

private def arc (u v : Levels D) : Prop :=
  left D u < right D u ∧ left D v < right D v ∧ right D u = left D v
private def base : SimpleGraph (Levels D) where
  Adj u v := arc D u v ∨ arc D v u
  symm.symm _ _ := Or.symm
  loopless.irrefl u := by
    rintro (h|h) <;> exact (ne_of_lt h.1) h.2.2.symm

private theorem base_tri : (base D).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x,y,z,h₁,h₂,h₃,_⟩ := is3Clique_iff.mp hs
  change arc D x y ∨ arc D y x at h₁
  change arc D x z ∨ arc D z x at h₂
  change arc D y z ∨ arc D z y at h₃
  simp only [arc] at h₁ h₂ h₃
  grind

private def fan (b : K) (L : Set D.Z) : Prop :=
  ∀ p ∈ L, ∀ q ∈ L, p ≠ q → D.d p q = b
private def master (p : D.Z) : Set (Levels D) :=
  {u | left D u < right D u ∧ fan D (right D u) (label D u) ∧ p ∈ label D u}

variable [LinearOrder (K × Set D.Z)]
private theorem adm {p q : D.Z} (hpq : p ≠ q) {a b : K} (hd : D.d p q = a) (hab : a < b)
    {L : Set D.Z} (hL : fan D b L) (hq : q ∈ L) :
    Admiss (base D) (lev D a b L) (master D p) (master D q) := by
  refine ⟨⟨hab, hL, hq⟩, fun k _ hp hk => Or.inl ⟨hp.1, hab, ?_⟩⟩
  exact (hp.2.1 p hp.2.2 q hk.2.2 hpq).symm.trans hd

private theorem master_prop
    (hk : ∀ f : K → Set (Set ℕ), ¬Injective f)
    (ht : ∀ f : T → (K → Set ℕ) × ℕ, ¬Injective f) : MasterRamsey (base D) := by
  classical
  intro F
  let g (p q : D.Z) (b : K) (L : Set D.Z) :=
    F (lev D (D.d p q) b L) (master D p) (master D q)
  let tab (p q : D.Z) (b : K) : Set ℕ := {n | ∃ L, fan D b L ∧ q ∈ L ∧ g p q b L = n}
  obtain ⟨z, E, hE⟩ := D.extract tab
  let e (a : K) (v : T) := E (toLex (a,v))
  have before {a b : K} (h : a < b) (v w : T) : toLex (a,v) < toLex (b,w) := Prod.Lex.left _ _ h
  have inside (a : K) {v w : T} (h : v < w) : toLex (a,v) < toLex (a,w) := Prod.Lex.right _ h
  have fiber (a : K) := find_big_fiber ht (fun v : T => tab (e a v) z)
  choose t fibers nobound using fiber
  obtain ⟨a,b,c,hab,hbc,htab⟩ := shift_pigeonhole K t hk
  obtain ⟨⟨v,hv⟩⟩ := fibers a
  let p := e a v
  let L : Set D.Z := Set.range (fun (s : {w : T // tab (e b w) z = t b}) => e b s)
  have hL : fan D b L := by
    rintro _ ⟨⟨s, _⟩,rfl⟩ _ ⟨⟨u, _⟩,rfl⟩ hne
    rcases lt_trichotomy s u with h | h | h
    · exact (hE _ _ (inside b h)).1
    · exact (hne (congrArg (e b) h)).elim
    · rw [D.symm]
      exact (hE _ _ (inside b h)).1
  let f (s : {w : T // tab (e b w) z = t b}) := g p (e b s) b L
  have dup := nobound b f
  unfold Injective at dup
  push Not at dup
  obtain ⟨w1,w2,hew,hne⟩ := dup
  have neval : w1.val ≠ w2.val := fun h => hne (Subtype.ext h)
  wlog hwu : w1.val < w2.val generalizing w1 w2 with other
  · exact other w2 w1 hew.symm hne.symm neval.symm ((lt_or_gt_of_ne neval).resolve_left hwu)
  let q := e b w1.val
  let r := e b w2.val
  have hpqord := before hab v w1.val
  have hprord := before hab v w2.val
  have hqrord := inside b hwu
  have dpq : D.d p q = a := (hE _ _ hpqord).1
  have dpr : D.d p r = a := (hE _ _ hprord).1
  have dqr : D.d q r = b := (hE _ _ hqrord).1
  have tpq : tab p q = tab p z := (hE _ _ hpqord).2
  have tqr : tab q r = tab q z := (hE _ _ hqrord).2
  have hq : q ∈ L := ⟨w1,rfl⟩
  have hr : r ∈ L := ⟨w2,rfl⟩
  have hn : g p q b L ∈ tab p q b := ⟨L,hL,hq,rfl⟩
  have htf : tab p q b = tab q r c := by
    rw [tpq, show tab p z = t a from hv, htab, tqr, show tab q z = t b from w1.2]
  rw [htf] at hn
  obtain ⟨L',hL',hr',he'⟩ := hn
  refine ⟨lev D a b L, lev D b c L', master D p, master D q, master D r,
    Prod.Lex.left _ _ hbc,
    adm D (E.injective.ne hpqord.ne) dpq hab hL hq,
    adm D (E.injective.ne hprord.ne) dpr hab hL hr,
    adm D (E.injective.ne hqrord.ne) dqr hbc hL' hr', ?_, ?_⟩
  · change g p q b L = g p r b L at hew
    simpa only [g, dpq, dpr] using hew
  · simpa only [g, dpq, dqr] using he'.symm

end Marked

/-- Deduce the required level graph from the thick-comb extraction lemma. -/
theorem exists_master_of_extraction
    (H : ∀ (K T : Type) [LinearOrder K] [WellFoundedLT K] [Nonempty K]
      [LinearOrder T] [WellFoundedLT T] [Nonempty T], Nonempty (ThickComb K T)) :
    ∃ (I : Type) (_o : LinearOrder I) (_ : WellFoundedLT I) (B : SimpleGraph I),
      B.CliqueFree 3 ∧ MasterRamsey B := by
  classical
  let K := Set (Set (Set ℕ))
  let T := Set ((K → Set ℕ) × ℕ)
  obtain ⟨oK,wK⟩ := exists_wellFoundedLT K
  let := oK
  let := wK
  obtain ⟨oT,wT⟩ := exists_wellFoundedLT T
  let := oT
  let := wT
  obtain ⟨D⟩ := H K T
  obtain ⟨o,w⟩ := exists_wellFoundedLT (K × Set D.Z)
  let := o
  let := w
  refine ⟨Levels D, inferInstance, inferInstance, base D, base_tri D, ?_⟩
  exact master_prop D (fun f => Function.cantor_injective f) (fun f => Function.cantor_injective f)

end E595
