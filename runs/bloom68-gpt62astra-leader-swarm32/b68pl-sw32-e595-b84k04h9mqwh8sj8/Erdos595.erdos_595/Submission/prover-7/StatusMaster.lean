import Mathlib

/-! A cardinal-free registry construction for binary branch tests. -/
namespace E595Master
universe u

abbrev F (B : Type u) := B × B × ℕ
structure Round (B : Type u) where
  bits : Set (F B)
structure Seed (B D : Type u) where
  test : D
  prev : F B → Option (Round B)
  colors : F B → B → Option ℕ
structure Key (B D : Type u) where
  read : List (F B) → Seed B D
abbrev J (B D : Type u) := Round B ×ₗ Key B D
variable {B D : Type u}
private abbrev lab (t : J B D) : Seed B D := (ofLex t).2.read []
private abbrev ref (t : J B D) (p : F B) : Option (J B D) :=
  ((lab t).prev p).map fun i ↦ toLex (i, ⟨fun l => (ofLex t).2.read (p :: l)⟩)
private def key (s : Seed B D) (w : F B → Option (J B D)) : Key B D := ⟨fun
  | [] => s
  | p::t => match w p with
    | none => s
    | some j => (ofLex j).2.read t⟩
private theorem ref_key (i : Round B) (d : D) (w : F B → Option (J B D))
    (g : F B → B → Option ℕ) (z : F B) :
    ref (toLex (i, key ⟨d, fun p => (w p).map fun j => (ofLex j).1, g⟩ w)) z = w z := by
  simp only [ref, lab, key, ofLex_toLex]
  cases h : w z with
  | none => simp
  | some j => simp; rfl

variable {A V : Type u} [LinearOrder (Round B)] [LinearOrder (Key B D)]
  [WellFoundedLT (Round B)] [WellFoundedLT (Key B D)]
abbrev Bundle (B D A : Type u) := J B D → A
variable (row : Bundle B D A → B → V) (c : V → V → Option ℕ)
variable (head : D → B) (reach : D → Set B) (pnt : A) (ctr : D → A)
private def digit (u : J B D) : Option (Bundle B D A) → A
  | none => ctr (lab u).test
  | some _ => pnt
private def Pass (t : J B D) (rec : ∀ u < t, Option (Bundle B D A)) (x : Bundle B D A) : Prop :=
  ∀ (z : F B) (u : J B D) (hu : u < t) (y : Bundle B D A), ref t z = some u →
    rec u hu = some y → ∀ b, c (row y (head (lab u).test)) (row x b) = (lab t).colors z b
private def Adm (t : J B D) (rec : ∀ u<t, Option (Bundle B D A)) (x : Bundle B D A) : Prop :=
  (∀ u (hu : u<t), x u = digit pnt ctr u (rec u hu)) ∧ x t=ctr (lab t).test ∧ Pass row c head t rec x
open Classical in
private noncomputable def step (t : J B D) (rec : ∀ u<t, Option (Bundle B D A)) : Option (Bundle B D A) :=
  if h : ∃ x, Adm row c head pnt ctr t rec x then some h.choose else none
private noncomputable def play : J B D → Option (Bundle B D A) :=
  WellFounded.fix wellFounded_lt (step row c head pnt ctr)
private noncomputable abbrev Hist (t : J B D) := fun (u : J B D) (_ : u < t) => play row c head pnt ctr u
private theorem play_spec (t : J B D) {x} (h : play row c head pnt ctr t = some x) :
    Adm row c head pnt ctr t (Hist row c head pnt ctr t) x := by
  change (wellFounded_lt.fix (_) t) = _ at h
  rw [WellFounded.fix_eq] at h
  unfold step at h
  split at h
  next p => obtain rfl := Option.some.inj h; exact p.choose_spec
  contradiction
private theorem play_ne (t : J B D)
    (h : ∃ x, Adm row c head pnt ctr t (Hist row c head pnt ctr t) x) :
    play row c head pnt ctr t ≠ none := by
  change (wellFounded_lt.fix (_) t) ≠ _
  rw [WellFounded.fix_eq]
  change step row c head pnt ctr t (Hist row c head pnt ctr t) ≠ none
  simp [step, h]
omit [WellFoundedLT (Round B)] in
private theorem stable {T : Type u} (U W : Round B → Set T) (hk : ∀ a : Round B → T, ¬ Function.Injective a) (h1 : ∀ i, U i ⊆ W i)
    (h2 : ∀ ⦃i j⦄, i < j → W i ⊆ U j) : ∃ i, U i = W i := by
  classical
  by_contra! he
  have hw (i) : ∃ z, z ∈ W i ∧ z ∉ U i := by
    by_contra! h; exact he i (Set.Subset.antisymm (h1 i) h)
  choose a ha hb using hw
  apply hk a
  intro i j hij
  rcases lt_trichotomy i j with h|h|h
  · exact ((hb j) (hij ▸ h2 h (ha i))).elim
  · exact h
  · exact ((hb i) (hij.symm ▸ h2 h (ha j))).elim

/-- A split-count safe tracing gives an obstruction registry on the labels `B`. -/
theorem exists_registry
    (hsplit : ∀ (x y : Bundle B D A) (t : J B D) (d : D) (l : B),
      (∀ u < t, x u = y u) → x t = ctr d → y t = pnt → l ∈ reach d →
      ∃ n, c (row x (head d)) (row y l) = some n)
    (htri : ∀ w a b n, c w a = some n → c w b = some n → c a b = some n → False) :
    ∃ R : B → B → Set ℕ, (∀ a b, R a b = R b a) ∧ ∀ d : D, ∃ f : B → ℕ,
      (∀ l ∈ reach d, f l ∉ R (head d) l) ∧
      (∀ l ∈ reach d, ∀ l' ∈ reach d, f l = f l' → f l ∈ R l l') := by
  classical
  let game := play row c head pnt ctr
  let m : Bundle B D A := fun t => digit pnt ctr t (game t)
  let pay (t : J B D) (b : B) : Option ℕ := (game t).bind fun y => c (row y (head (lab t).test)) (row m b)
  let wit (z : F B) (t : J B D) := pay t z.1 = some z.2.2 ∧ pay t z.2.1 = some z.2.2
  let lo (i : Round B) : Set (F B) := {z | ∃ t, (ofLex t).1 < i ∧ wit z t}
  let hi (i : Round B) : Set (F B) := {z | ∃ t, (ofLex t).1 ≤ i ∧ wit z t}
  obtain ⟨i, hstable⟩ := stable lo hi (fun f hinj => Function.cantor_injective (fun z => f ⟨z⟩)
    (fun _ _ h => congrArg Round.bits (hinj h))) (fun i _ h =>
      let ⟨t,ht,hz⟩ := h; ⟨t,ht.le,hz⟩) (fun _ _ hij _ h =>
      let ⟨t,ht,hz⟩ := h; ⟨t,ht.trans_lt hij,hz⟩)
  let R (a b : B) := {n : ℕ | (a,b,n) ∈ lo i}
  refine ⟨R, fun a b => ?_, fun d => ?_⟩
  · ext n
    change (∃ t, (ofLex t).1 < i ∧ pay t a = some n ∧ pay t b = some n) ↔
      (∃ t, (ofLex t).1 < i ∧ pay t b = some n ∧ pay t a = some n)
    aesop
  let W (z : F B) : Option (J B D) := if hz : z ∈ lo i then some hz.choose else none
  have Wgood (z) (hz : z ∈ lo i) : ∃u, W z = some u ∧ (ofLex u).1 < i ∧ wit z u :=
    ⟨hz.choose, by simp only [W, dif_pos hz], hz.choose_spec⟩
  let g (z : F B) (b : B) := (W z).bind fun u => pay u b
  let q : Key B D := key ⟨d, fun z => (W z).map fun u => (ofLex u).1, g⟩ W
  let t : J B D := toLex (i,q)
  have hd : (lab t).test = d := rfl
  have hg (z b) : (lab t).colors z b = g z b := rfl
  have href (z) : ref t z = W z := ref_key i d W g z
  have hpass : Pass row c head t (Hist row c head pnt ctr t) m := by
    intro z u hu y hr hp b
    rw [href] at hr
    change game u = some y at hp
    simp only [hg, g, hr, Option.bind_some, pay, hp]
  have hgame : game t ≠ none := by
    intro bad
    have hct : m t = ctr (lab t).test := by simp [m,bad,digit]
    exact play_ne row c head pnt ctr t ⟨m, (fun _ _ => rfl), hct, hpass⟩ bad
  obtain ⟨x,hx⟩ : ∃ x, game t = some x := Option.ne_none_iff_exists'.mp hgame
  obtain ⟨hpre,hcenter,hxt⟩ := play_spec row c head pnt ctr t hx
  rw [hd] at hcenter
  have hm : m t = pnt := by simp [m, hx, digit]
  let v := row x (head d)
  let f (l : B) := (c v (row m l)).getD 0
  have hf (l) (hl : l ∈ reach d) : c v (row m l) = some (f l) := by
    obtain ⟨n,hn⟩ := hsplit x m t d l hpre hcenter hm hl
    change c v (row m l) = some n at hn
    simp [f,hn]
  refine ⟨f, ?_, ?_⟩
  · intro l hl hn
    let z : F B := (head d,l,f l)
    obtain ⟨u,huW,hu,hua,hub⟩ := Wgood z hn
    have hut : u < t := Prod.Lex.left _ _ hu
    change pay u (head d) = some (f l) at hua
    change pay u l = some (f l) at hub
    cases hp : game u with
    | none => simp [pay, hp] at hua
    | some y =>
      have hy := hxt z u hut y ((href z).trans huW) hp (head d)
      have h1 : c (row y (head (lab u).test)) v = some (f l) := by
        calc _ = g z (head d) := hy.trans (hg _ _)
             _ = _ := by simpa [g, huW] using hua
      have h2 : c (row y (head (lab u).test)) (row m l) = some (f l) := by
        simpa [pay,hp] using hub
      exact htri _ _ _ _ h1 h2 (hf _ hl)
  · intro l hl l' hl' heq
    change (l,l',f l) ∈ lo i
    rw [hstable]
    refine ⟨t, le_rfl, ?_, ?_⟩
    · simp [pay, hx,hd,←hf l hl,v]
    · simp [pay, hx,hd,heq,←hf l' hl',v]

end E595Master

#print axioms E595Master.exists_registry
