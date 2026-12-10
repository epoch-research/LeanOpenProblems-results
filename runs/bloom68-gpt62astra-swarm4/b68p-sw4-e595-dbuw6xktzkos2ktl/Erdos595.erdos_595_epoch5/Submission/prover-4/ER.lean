import FormalConjecturesUtil

/-! # Finite-exponent positive Erdős–Rado relations for arbitrary colors -/

namespace ER595

universe u

private noncomputable def pick {A : Type u} [Nonempty A] [LinearOrder A] [WellFoundedLT A]
    (s : Set A) : A := by
  classical
  exact if h : s.Nonempty then wellFounded_lt.min s h else Classical.ofNonempty

private theorem pick_mem {A : Type u} [Nonempty A] [LinearOrder A] [WellFoundedLT A]
    (s : Set A) (hs : s.Nonempty) : pick s ∈ s := by
  classical
  simpa [pick, hs] using wellFounded_lt.min_mem s hs

private theorem pick_le {A : Type u} [Nonempty A] [LinearOrder A] [WellFoundedLT A]
    (s : Set A) {v : A} (hv : v ∈ s) : pick s ≤ v := by
  classical
  have hs : s.Nonempty := ⟨v, hv⟩
  simpa [pick, hs] using wellFounded_lt.min_le hv

section Step
variable {A I C : Type u} {n : ℕ} [Nonempty A] [LinearOrder A] [WellFoundedLT A]
    [LinearOrder I] [WellFoundedLT I] (F : (Fin n → A) → A → C)

private def cand (b : A) (i : I) (t : ∀ j, j < i → A) : Set A :=
  {x | (∀ j hj, x ≠ t j hj) ∧ ∀ (p : Fin n → I) (hp : ∀ k, p k < i),
    F (fun k ↦ t (p k) (hp k)) x = F (fun k ↦ t (p k) (hp k)) b}

private noncomputable def path (b : A) : I → A :=
  wellFounded_lt.fix fun i t ↦ pick (cand F b i t)

private theorem path_eq (b : A) (i : I) :
    path F b i = pick (cand F b i fun j _ ↦ path F b j) :=
  wellFounded_lt.fix_eq _ _

private theorem path_det {b d : A}
    (h : ∀ p : Fin n → I, F (path F b ∘ p) b = F (path F d ∘ p) d) :
    ∀ i : I, path F b i = path F d i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    rw [path_eq F b i, path_eq F d i]
    congr 1
    ext v
    dsimp only [cand, Set.mem_ofPred_eq]
    have heqp (p : Fin n → I) (hp : ∀ k, p k < i) : path F b ∘ p = path F d ∘ p :=
      funext fun k ↦ ih _ (hp k)
    constructor <;> rintro ⟨hv, hw⟩
    · refine ⟨fun j hj ↦ (ih j hj) ▸ hv j hj, fun p hp ↦ ?_⟩
      change F (path F d ∘ p) v = F (path F d ∘ p) d
      rw [← h p, ← heqp p hp]
      exact hw p hp
    · refine ⟨fun j hj ↦ (ih j hj).symm ▸ hv j hj, fun p hp ↦ ?_⟩
      change F (path F b ∘ p) v = F (path F b ∘ p) b
      rw [h p, heqp p hp]
      exact hw p hp

/-- Obtain an increasing end-homogeneous sequence for a tuple-coloring. The large domain
only needs to be too large to inject into the type of the possible branch histories. -/
theorem endHom (big : ∀ e : A → I × ((Fin n → I) → C), ¬Function.Injective e) :
    ∃ (a : I → A) (b : A), StrictMono a ∧ ∀ (i : I) (p : Fin n → I),
      (∀ k, p k < i) → F (a ∘ p) (a i) = F (a ∘ p) b := by
  classical
  have hx : ∃ b : A, ∀ i : I, path F b i ≠ b := by
    by_contra! no
    choose t ht using no
    let e (b : A) : I × ((Fin n → I) → C) := (t b, fun p ↦ F (path F b ∘ p) b)
    apply big e
    intro b d he
    have ht' : t b = t d := congrArg Prod.fst he
    have hp : ∀ p, F (path F b ∘ p) b = F (path F d ∘ p) d :=
      fun p ↦ congrFun (congrArg Prod.snd he) p
    exact (ht b).symm.trans <| (path_det F hp _).trans <| ht' ▸ ht d
  obtain ⟨b, hb⟩ := hx
  let a := path F b (I := I)
  let D (i : I) := cand F b i fun j _ ↦ a j
  have hD (i : I) : a i = pick (D i) := path_eq F b i
  have hbD (i : I) : b ∈ D i := ⟨fun j _ ↦ (hb j).symm, fun _ _ ↦ rfl⟩
  have haD (i : I) : a i ∈ D i := hD i ▸ pick_mem _ ⟨_, hbD i⟩
  have hm : StrictMono a := by
    intro i j hij
    have hji := haD j
    have hjD : a j ∈ D i :=
      ⟨fun k hk ↦ hji.1 k (hk.trans hij), fun p hp ↦ hji.2 p fun k ↦ (hp k).trans hij⟩
    exact lt_of_le_of_ne (hD i ▸ pick_le _ hjD) (hji.1 i hij).symm
  exact ⟨a, b, hm, fun i p hp ↦ (haD i).2 p hp⟩
end Step

private def Power (X : Type u) : Type u := Set X

private instance {X : Type u} : Nonempty (Power X) := ⟨(∅ : Set X)⟩

/-- Arbitrarily large homogeneous well-ordered sets for colorings of increasing finite tuples. -/
theorem partition (n : ℕ) (C J : Type u) [Nonempty C] [Nonempty J]
    [LinearOrder J] [WellFoundedLT J] :
    ∃ (A : Type u) (_ : Nonempty A) (_ : LinearOrder A) (_ : WellFoundedLT A),
      ∀ c : (Fin n → A) → C, ∃ (e : J → A), StrictMono e ∧
        ∃ r, ∀ p : Fin n → J, StrictMono p → c (e ∘ p) = r := by
  classical
  induction n with
  | zero =>
    refine ⟨J, inferInstance, inferInstance, inferInstance, fun c ↦ ⟨id, strictMono_id, c (fun k ↦ k.elim0), fun p _ ↦ ?_⟩⟩
    congr 1
    ext k; exact k.elim0
  | succ n ih =>
    obtain ⟨I, iNe, iOrd, iWell, hi⟩ := ih
    let A := Power (I × ((Fin n → I) → C))
    obtain ⟨aOrd, aWell⟩ := exists_wellFoundedLT A
    refine ⟨A, inferInstance, aOrd, aWell, fun c ↦ ?_⟩
    let F (t : Fin n → A) (v : A) : C := c (Fin.snoc t v)
    obtain ⟨a, b, ha, he⟩ := endHom (I := I) F Function.cantor_injective
    obtain ⟨e, hem, r, hr⟩ := hi fun p ↦ F (a ∘ p) b
    refine ⟨a ∘ e, ha.comp hem, r, fun p hp ↦ ?_⟩
    let p' := p ∘ Fin.castSucc
    have hpm : StrictMono p' := hp.comp Fin.strictMono_castSucc
    have eqn := he (e (p (Fin.last n))) (e ∘ p') (fun k ↦ hem (hp (Fin.castSucc_lt_last k)))
    apply Eq.trans _ ((eqn.trans (hr _ hpm)) : F (a ∘ e ∘ p') (a (e (p (Fin.last n)))) = r)
    dsimp only [F]
    congr 1
    funext k
    refine Fin.lastCases ?_ (fun l ↦ ?_) k <;> simp [p', Function.comp_def]

end ER595
