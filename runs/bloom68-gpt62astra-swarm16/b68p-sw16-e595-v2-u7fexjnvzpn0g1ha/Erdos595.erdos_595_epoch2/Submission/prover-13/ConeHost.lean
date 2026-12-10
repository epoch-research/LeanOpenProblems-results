import FormalConjecturesUtil

/-! A layered, set-sized graph in which every triangle-free lower neighborhood
is realized by many color-identical vertices on a specified level. -/
namespace Erdos595
open Set Function Cardinal
open scoped Cardinal
universe u

/-- `U` tags different requests at a single level and `B` indexes simultaneous
vertices with the same colored rays. -/
structure ConeHost (J U B : Type u) [LinearOrder J] where
  V : Type u
  G : SimpleGraph V
  lvl : V → J
  tag : V → U
  free4 : G.CliqueFree 4
  same : ∀ ⦃x y : V⦄, lvl x = lvl y → ¬ G.Adj x y
  cone : ∀ (c : V → V → ℕ) (i : J) (t : U) (S : Set V),
    (∀ x ∈ S, lvl x < i) →
    (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → G.Adj y z → False) →
    ∃ f : B ↪ V, (∀ b, lvl (f b) = i) ∧ (∀ b, tag (f b) = t) ∧
      (∀ b x, lvl x < i → (G.Adj x (f b) ↔ x ∈ S)) ∧
      (∀ b b' x, lvl x < i → c x (f b) = c x (f b'))

namespace ConeHost
variable {J U B : Type u} [LinearOrder J]
protected theorem infinite (H : ConeHost J U B) [Infinite B] [Nonempty J] [Nonempty U] :
    Infinite H.V := by
  obtain ⟨f, _⟩ := H.cone (fun _ _ => 0) (Classical.ofNonempty : J) (Classical.ofNonempty : U)
    ∅ (by simp) (by simp)
  exact Infinite.of_injective f f.injective

protected theorem cones (H : ConeHost J U B) (c : H.V → H.V → ℕ) (i : J) (S : U → Set H.V)
    (hS : ∀ t x, x ∈ S t → H.lvl x < i)
    (hT : ∀ t, ∀ x ∈ S t, ∀ y ∈ S t, ∀ z ∈ S t,
      H.G.Adj x y → H.G.Adj x z → H.G.Adj y z → False) :
    ∃ f : U × B ↪ H.V, (∀ t b, H.lvl (f (t,b)) = i) ∧
      (∀ t b x, H.lvl x < i → (H.G.Adj x (f (t,b)) ↔ x ∈ S t)) ∧
      (∀ t b b' x, H.lvl x < i → c x (f (t,b)) = c x (f (t,b'))) := by
  choose g gl gt ga gc using fun t => H.cone c i t (S t) (hS t) (hT t)
  let f : U × B ↪ H.V := {
    toFun := fun v => g v.1 v.2
    inj' := by
      rintro ⟨t,b⟩ ⟨t',b'⟩ h
      change g t b = g t' b' at h
      have ht : t = t' := (gt t b).symm.trans ((congrArg H.tag h).trans (gt t' b'))
      subst t'
      rw [(g t).injective h] }
  exact ⟨f,gl,ga,gc⟩
end ConeHost

namespace ConeConstruction
noncomputable section
private theorem pigeon {P B : Type u} (h : Set (P × B) → P) :
    ∃ p : P, Nonempty (B ↪ {s // h s = p}) := by
  classical
  by_contra! hn
  have hle (p : P) : #({s // h s = p}) ≤ #B := by
    apply le_of_not_ge
    exact fun ha => (hn p).false (Classical.choice ((Cardinal.le_def _ _).mp ha))
  have h₁ : #(Set (P × B)) = #((p : P) × {s // h s = p}) :=
    Cardinal.mk_congr (Equiv.sigmaFiberEquiv h).symm
  have h₂ : #(Set (P × B)) ≤ #(P × B) := calc
    _ = _ := h₁
    _ = Cardinal.sum (fun p : P => #{s // h s = p}) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : P => #B) := Cardinal.sum_le_sum _ _ hle
    _ = #(P × B) := by rw [Cardinal.sum_const, Cardinal.mk_prod]
  rw [Cardinal.mk_set] at h₂
  exact (Cardinal.cantor _).not_ge h₂

variable (J U B : Type u) [LinearOrder J] [WellFoundedLT J]
private def sector (i : J) (A : (j : J) → j < i → Type u) : Type u :=
  (j : {j : J // j < i}) × A j j.property
private def body (i : J) (A : (j : J) → j < i → Type u) : Type u :=
  let O := sector J i A
  Set O × U × Set ((O → ℕ) × B)
private def layer : J → Type u := wellFounded_lt.fix (C := fun _ => Type u) (body J U B)
private abbrev old (i : J) : Type u := sector J i (fun j _ => layer J U B j)
private def unpack (i : J) : layer J U B i ≃
    Set (old J U B i) × U × Set ((old J U B i → ℕ) × B) :=
  Equiv.cast (WellFounded.fix_eq wellFounded_lt (body J U B) i)
private abbrev Raw : Type u := (j : J) × layer J U B j
variable {J U B}
private def low (v : Raw J U B) (i : J) (h : v.1 < i) : old J U B i := ⟨⟨v.1, h⟩, v.2⟩
private def forget (i : J) (x : old J U B i) : Raw J U B := ⟨x.1.val, x.2⟩
private def Inp (a b : Raw J U B) : Prop :=
  ∃ h : a.1 < b.1, low a b.1 h ∈ (unpack J U B b.1 b.2).1
private def Rel (a b : Raw J U B) : Prop := Inp a b ∨ Inp b a
private def Good (v : Raw J U B) : Prop :=
  ∀ x y z : Raw J U B, Inp x v → Inp y v → Inp z v → Rel x y → Rel x z → Rel y z → False
variable (J U B)
private abbrev Actual : Type u := {v : Raw J U B // Good v}
private def graph : SimpleGraph (Actual J U B) where
  Adj a b := Rel a.val b.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => by rcases h with ⟨h,_⟩ | ⟨h,_⟩ <;> exact lt_irrefl _ h⟩
private theorem noFour : (graph J U B).CliqueFree 4 := by
  classical
  intro s hs
  have h : s.Nonempty := Finset.card_pos.mp (by rw [hs.card_eq]; decide)
  obtain ⟨v,hv,hm⟩ := s.exists_max_image (fun q : Actual J U B => q.val.1) h
  let A := s.erase v
  have ha : A.card = 3 := by simp [A, Finset.card_erase_of_mem hv, hs.card_eq]
  have hc : (graph J U B).IsNClique 3 A :=
    ⟨(fun x hx y hy ne => hs.isClique (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) ne),ha⟩
  obtain ⟨a,b,d,hab,had,hbd,hh⟩ := SimpleGraph.is3Clique_iff.mp hc
  have hin (x : Actual J U B) (hx : x ∈ A) : Inp x.val v.val := by
    obtain ⟨hne, hxs⟩ := Finset.mem_erase.mp hx
    have hr := hs.isClique hxs hv hne
    rcases hr with h' | ⟨h',_⟩
    · exact h'
    · exact False.elim ((hm x hxs).not_gt h')
  exact v.property a b d (hin a (by simp [hh])) (hin b (by simp [hh]))
    (hin d (by simp [hh])) hab had hbd

private def owner (v : Actual J U B) : U := (unpack J U B v.val.1 v.val.2).2.1
private theorem many (c : Actual J U B → Actual J U B → ℕ) (i : J) (t : U)
    (S : Set (Actual J U B)) (hS : ∀ x ∈ S, x.val.1 < i)
    (hT : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
       (graph J U B).Adj x y → (graph J U B).Adj x z → (graph J U B).Adj y z → False) :
    ∃ f : B ↪ Actual J U B, (∀ b, (f b).val.1 = i) ∧ (∀ b, owner J U B (f b) = t) ∧
      (∀ b x, x.val.1 < i → ((graph J U B).Adj x (f b) ↔ x ∈ S)) ∧
      (∀ b b' x, x.val.1 < i → c x (f b) = c x (f b')) := by
  classical
  let O := old J U B i
  let D := Set ((O → ℕ) × B)
  let L : Set O := {q | ∃ x ∈ S, x.val = forget i q}
  let raw : D → Raw J U B := fun d => ⟨i,(unpack J U B i).symm (L,t,d)⟩
  have hr (v : Raw J U B) (d : D) : Inp v (raw d) ↔ ∃ x ∈ S, x.val = v := by
    constructor
    · rintro ⟨h,h'⟩
      change low v i h ∈ (unpack J U B i ((unpack J U B i).symm (L,t,d))).1 at h'
      rw [Equiv.apply_symm_apply] at h'
      exact h'
    · rintro ⟨x,hx,rfl⟩
      refine ⟨hS x hx, ?_⟩
      change low x.val i _ ∈ (unpack J U B i ((unpack J U B i).symm (L,t,d))).1
      rw [Equiv.apply_symm_apply]
      exact ⟨x,hx,rfl⟩
  have good (d : D) : Good (raw d) := by
    intro x y z hx hy hz
    obtain ⟨x',hx',rfl⟩ := (hr x d).mp hx
    obtain ⟨y',hy',rfl⟩ := (hr y d).mp hy
    obtain ⟨z',hz',rfl⟩ := (hr z d).mp hz
    exact hT x' hx' y' hy' z' hz'
  let vertex (d : D) : Actual J U B := ⟨raw d,good d⟩
  have hi : Injective vertex := by
    intro a b hab
    have e := congrArg Subtype.val hab
    change Sigma.mk i ((unpack J U B i).symm (L,t,a)) = Sigma.mk i ((unpack J U B i).symm (L,t,b)) at e
    exact congrArg (fun p => p.2.2) ((unpack J U B i).symm.injective (eq_of_heq (Sigma.mk.inj e).2))
  let profile (d : D) (q : O) : ℕ := if h : Good (forget i q) then c ⟨_,h⟩ (vertex d) else 0
  obtain ⟨p,⟨e⟩⟩ := pigeon profile
  let f : B ↪ Actual J U B := (e.trans (Embedding.subtype _)).trans ⟨vertex,hi⟩
  refine ⟨f,fun _ => rfl,?_,?_,?_⟩
  · intro b
    change (unpack J U B i ((unpack J U B i).symm (L,t,_))).2.1 = t
    rw [Equiv.apply_symm_apply]
  · intro b x hx
    constructor
    · rintro (hin | ⟨hrev,_⟩)
      · obtain ⟨z,hz,he⟩ := (hr _ _).mp hin
        exact (Subtype.ext he : z = x) ▸ hz
      · exact (lt_asymm hx hrev).elim
    · intro h
      exact Or.inl ((hr _ _).mpr ⟨x,h,rfl⟩)
  · intro b b' x hx
    have he : profile (e b).val = profile (e b').val := (e b).property.trans (e b').property.symm
    have hf : forget i (low x.val i hx) = x.val := rfl
    simpa [profile,hf,x.property,f, Embedding.trans] using congrFun he (low x.val i hx)
end

/-- Set-sized high-multiplicity universal cone host on well-ordered levels. -/
noncomputable def make (J U B : Type u) [LinearOrder J] [WellFoundedLT J] : ConeHost J U B where
  V := Actual J U B
  G := graph J U B
  lvl x := x.val.1
  tag := owner J U B
  free4 := noFour J U B
  same := by
    rintro x y h (⟨h',_⟩|⟨h',_⟩)
    · exact h.not_lt h'
    · exact h.not_gt h'
  cone := many J U B
end ConeConstruction
end Erdos595
