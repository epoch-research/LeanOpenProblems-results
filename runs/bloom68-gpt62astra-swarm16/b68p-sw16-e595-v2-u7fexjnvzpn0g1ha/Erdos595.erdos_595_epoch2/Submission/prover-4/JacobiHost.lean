import FormalConjecturesUtil

/-! A height-stratified universal cone graph, with jointly indexed color-twin batches. -/
namespace Erdos595.Jacobi

open Set SimpleGraph Function
universe u

structure Host (J U B : Type u) [LinearOrder J] where
  V : Type u
  G : SimpleGraph V
  level : V → J
  noSame (v w : V) (h : level v = level w) : ¬ G.Adj v w
  free4 : G.CliqueFree 4
  cones (d : V → V → ℕ) (j : J) (S : U → Set V)
      (small : ∀ i v, v ∈ S i → level v < j)
      (tri : ∀ i a b c, a ∈ S i → b ∈ S i → c ∈ S i →
        G.Adj a b → G.Adj a c → G.Adj b c → False) :
    ∃ f : (U × B) ↪ V,
      (∀ q, level (f q) = j) ∧
      (∀ i b v, level v < j → (G.Adj v (f (i,b)) ↔ v ∈ S i)) ∧
      (∀ i b b' v, level v < j → d v (f (i,b)) = d v (f (i,b')))

noncomputable section

private theorem bigFiber {Q B : Type u} (d : Set (Q × B) → Q) :
    ∃ q, Nonempty (B ↪ {s : Set (Q × B) // d s = q}) := by
  classical
  by_contra! bad
  have H (q : Q) : Nonempty ({s : Set (Q × B) // d s = q} ↪ B) :=
    (Embedding.total _ _).resolve_left (not_nonempty_iff.mpr <| bad q)
  let e (q : Q) : {s // d s = q} ↪ B := (H q).some
  let enc (s : Set (Q × B)) : Q × B := (d s, e (d s) ⟨s,rfl⟩)
  apply cantor_injective enc
  intro a b hab
  have E : d a = d b := congrArg Prod.fst hab
  have ha : (⟨a, E⟩ : {s : Set (Q × B) // d s = d b}) = ⟨b, rfl⟩ := by
    apply (e (d b)).injective
    have aux (q q' : Q) (h : q = q') (s : Set (Q × B)) (hp : d s = q) :
        e q ⟨s,hp⟩ = e q' ⟨s,hp.trans h⟩ := by subst q'; rfl
    exact (aux (d a) (d b) E a rfl).symm.trans (congrArg Prod.snd hab)
  exact congrArg Subtype.val ha

variable (J U B : Type u) [LinearOrder J] [WellFoundedLT J]

private def shape (j : J) (r : (k : J) → k < j → Type u) : Type u :=
  let P := (k : {k : J // k < j}) × r k.1 k.2
  Set P × U × Set ((P → ℕ) × B)

private def atLevel : J → Type u := wellFounded_lt.fix (shape J U B)

private abbrev Past (j : J) := (k : {k : J // k < j}) × atLevel J U B k.1
private abbrev Raw := (j : J) × atLevel J U B j

private def unroll (j : J) : atLevel J U B j ≃
    Set (Past J U B j) × U × Set ((Past J U B j → ℕ) × B) :=
  Equiv.cast <| WellFounded.fix_eq ..

private def prior (v w : Raw J U B) : Prop :=
  ∃ h : v.1 < w.1, (⟨⟨v.1, h⟩, v.2⟩ : Past J U B w.1) ∈ (unroll J U B w.1 w.2).1

private def RG : SimpleGraph (Raw J U B) where
  Adj v w := prior J U B v w ∨ prior J U B w v
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun v => by rintro (⟨h,_⟩|⟨h,_⟩) <;> exact (lt_irrefl _ h)⟩

private def Good (v : Raw J U B) : Prop :=
  ∀ a b c, prior J U B a v → prior J U B b v → prior J U B c v →
    (RG J U B).Adj a b → (RG J U B).Adj a c → (RG J U B).Adj b c → False
private abbrev Vert := {v : Raw J U B // Good J U B v}
private abbrev graph : SimpleGraph (Vert J U B) := (RG J U B).comap (fun v => v.1)
private abbrev lvl (v : Vert J U B) := v.1.1

private theorem prior_of_adj {v w : Vert J U B} (h : (graph J U B).Adj v w)
    (hle : lvl J U B v ≤ lvl J U B w) : prior J U B v.1 w.1 :=
  (show prior J U B v.1 w.1 ∨ prior J U B w.1 v.1 from h).resolve_right
    (fun ⟨hp, _⟩ => (not_lt_of_ge hle) hp)

private theorem free4 : (graph J U B).CliqueFree 4 := by
  classical
  intro s hs
  have hne : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; decide : 0 < s.card)
  obtain ⟨p, hp, hmax⟩ := s.exists_max_image (lvl J U B) hne
  have h3 : (s.erase p).card = 3 := by rw [Finset.card_erase_of_mem hp, hs.card_eq]
  have h3cl : (graph J U B).IsNClique 3 (s.erase p) :=
    ⟨hs.isClique.subset (by simpa using Finset.erase_subset p s), h3⟩
  obtain ⟨a,b,c,hab,hac,hbc,hs'⟩ := SimpleGraph.is3Clique_iff.mp h3cl
  have hprior (v : Vert J U B) (hv : v ∈ ({a,b,c} : Finset _)) : prior J U B v.1 p.1 := by
    rw [← hs'] at hv
    obtain ⟨hvp,hvs⟩ := Finset.mem_erase.mp hv
    exact prior_of_adj J U B (hs.isClique hvs hp hvp) (hmax v hvs)
  exact p.2 _ _ _ (hprior a (by simp)) (hprior b (by simp)) (hprior c (by simp)) hab hac hbc

/-- A universal host exists at any well-ordered tower of heights. -/
theorem host : Nonempty (Host J U B) := by
  classical
  refine ⟨⟨Vert J U B, graph J U B, lvl J U B, ?_, free4 J U B, ?_⟩⟩
  · rintro v w eq h
    have hp := prior_of_adj J U B h eq.le
    exact (not_lt_of_ge eq.ge) hp.choose
  · intro d j S small tri
    let toRaw : Past J U B j → Raw J U B := fun p => ⟨p.1.1,p.2⟩
    let liftp (v : Vert J U B) (hv : lvl J U B v < j) : Past J U B j :=
      ⟨⟨v.1.1, hv⟩,v.1.2⟩
    let N (i : U) : Set (Past J U B j) := {p | ∃ v : Vert J U B, v ∈ S i ∧ toRaw p = v.1}
    let Q := Past J U B j → ℕ
    let raw (i : U) (t : Set (Q × B)) : Raw J U B :=
      ⟨j, (unroll J U B j).symm (N i, i, t)⟩
    have priorRaw (i : U) (t : Set (Q × B)) (p : Raw J U B) :
        prior J U B p (raw i t) ↔ ∃ v : Vert J U B, v ∈ S i ∧ p = v.1 := by
      constructor
      · rintro ⟨h,hmem⟩
        change (⟨⟨p.1, h⟩,p.2⟩ : Past J U B j) ∈
          ((unroll J U B j) ((unroll J U B j).symm (N i, i, t))).1 at hmem
        rw [Equiv.apply_symm_apply] at hmem
        obtain ⟨v,hv,heq⟩ := hmem
        exact ⟨v,hv,(by cases p; exact heq)⟩
      · rintro ⟨v,hv,rfl⟩
        refine ⟨small i v hv, ?_⟩
        change liftp v _ ∈ ((unroll J U B j) ((unroll J U B j).symm (N i, i, t))).1
        rw [Equiv.apply_symm_apply]
        exact ⟨v,hv,rfl⟩
    have valid (i : U) (t : Set (Q × B)) : Good J U B (raw i t) := by
      intro a b c ha hb hc hab hac hbc
      obtain ⟨a',ha',rfl⟩ := (priorRaw i t _).mp ha
      obtain ⟨b',hb',rfl⟩ := (priorRaw i t _).mp hb
      obtain ⟨c',hc',rfl⟩ := (priorRaw i t _).mp hc
      exact tri i a' b' c' ha' hb' hc' hab hac hbc
    let vert (i : U) (t : Set (Q × B)) : Vert J U B := ⟨raw i t, valid i t⟩
    let prof (i : U) (t : Set (Q × B)) : Q := fun p =>
      if h : Good J U B (toRaw p) then d ⟨toRaw p,h⟩ (vert i t) else 0
    choose q emb using fun i => bigFiber (prof i)
    let e (i : U) := (emb i).some
    let f (z : U × B) := vert z.1 (e z.1 z.2).1
    have injective : Injective f := by
      rintro ⟨i,b⟩ ⟨i',b'⟩ h
      have hr := congrArg Subtype.val h
      have hv := eq_of_heq (Sigma.mk.inj hr).2
      change (unroll J U B j).symm (N i,i,(e i b).1) = (unroll J U B j).symm (N i',i',(e i' b').1) at hv
      have := (unroll J U B j).symm.injective hv
      obtain rfl : i = i' := congrArg (fun v => v.2.1) this
      have hbb : (e i b).1 = (e i b').1 := congrArg (fun v => v.2.2) this
      rw [(e i).injective (Subtype.ext hbb)]
    refine ⟨⟨f,injective⟩, (fun _ => rfl), ?_, ?_⟩
    · intro i b v hv
      constructor
      · intro hadj
        obtain ⟨w,hw,eq⟩ := (priorRaw ..).mp (prior_of_adj J U B hadj hv.le)
        exact (Subtype.ext eq) ▸ hw
      · intro hm
        exact Or.inl ((priorRaw i (e i b).1 v.1).mpr ⟨v,hm,rfl⟩)
    · intro i b b' v hv
      have hd := congrFun ((e i b).2.trans (e i b').2.symm) (liftp v hv)
      simp only [prof, dif_pos (show Good J U B (toRaw (liftp v hv)) from v.2)] at hd
      have hx : (⟨toRaw (liftp v hv), v.2⟩ : Vert J U B) = v := by rcases v with ⟨⟨_,_⟩,_⟩; rfl
      rw [hx] at hd
      exact hd

end
end Erdos595.Jacobi
