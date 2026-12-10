import Submission.Upper.PoolFrame

/-! Padded groups for the short links. Each group has a root, sibling
branches, and a list of leaf ports on each branch. A dense subset of the
leaves of a large padding contains a full smaller grouping; the retained
siblings still have their original, fresh ordinary anchors. -/

namespace Erdos571.Local.Pool
open Finset SimpleGraph

variable {N V : Type} {G : SimpleGraph V} {b d : ℕ}

abbrev TwigPos (N : Type) (b d : ℕ) := N × Option (Fin b × Option (Fin d))

structure Twigs (G : SimpleGraph V) (N : Type) (b d : ℕ) where
  name : TwigPos N b d ↪ V
  stem : ∀ i j, G.Adj (name (i,none)) (name (i,some (j,none)))
  tip : ∀ i j l, G.Adj (name (i,some (j,none))) (name (i,some (j,some l)))

abbrev Twigs.leaf (W : Twigs G N b d) (i : N) (j : Fin b) (l : Fin d) := W.name (i,some (j,some l))

/-- Draw all padded groups at once on a two-sided board. -/
lemma Board.twigs [Fintype N] {Y : Finset V} {M : ℕ} (B : Board G Y M)
    (room : Fintype.card (TwigPos N b d) < M) :
    ∃ W : Twigs G N b d, ∀ i j l, W.leaf i j l ∈ Y := by
  let par : TwigPos N b d → Option (TwigPos N b d)
    | (_,none) => none
    | (i,some (_,none)) => some (i,none)
    | (i,some (j,some _)) => some (i,some (j,none))
  let rank : TwigPos N b d → ℕ
    | (_,none) => 0
    | (_,some (_,none)) => 1
    | (_,some (_,some _)) => 2
  let col : TwigPos N b d → Bool
    | (_,some (_,none)) => true
    | _ => false
  obtain ⟨f,ok,_,edge⟩ := B.forest par rank col (by
    rintro ⟨i,_|⟨j,_|l⟩⟩ p he <;> cases he <;> exact Nat.lt_succ_self _) (by
    rintro ⟨i,_|⟨j,_|l⟩⟩ p he <;> cases he <;> rfl) ∅ (by simpa using room)
  exact ⟨⟨f,fun i j ↦ edge (i,some (j,none)) _ rfl,fun i j l ↦ edge (i,some (j,some l)) _ rfl⟩,
    fun i j l ↦ B.ports (ok (i,some (j,some l)))⟩

lemma choose_in {X : Type} (N : Type) [Fintype N] (U : Finset X) (size : Fintype.card N ≤ U.card) :
    ∃ f : N ↪ X, ∀ i, f i ∈ U := by
  obtain ⟨f : N ↪ U⟩ := Function.Embedding.nonempty_of_card_le (α := N) (β := U) (by simpa only [Fintype.card_coe] using size)
  exact ⟨f.trans (Function.Embedding.subtype _),fun i ↦ (f i).2⟩

/-- Keep any fixed number of distinct rows with individually dense fibers. -/
private lemma rows {I J : Type} [Fintype I] [Fintype J] (N : Type) [Fintype N]
    (U : Finset (I × J)) {A : ℕ} (mass : Fintype.card I * Fintype.card J < A*U.card)
    (room : (2*A)*Fintype.card N ≤ Fintype.card I) :
    ∃ f : N ↪ I, ∀ i, Fintype.card J < (2*A)*(nbr univ (fun x y ↦ (x,y) ∈ U) (f i)).card := by
  classical
  let R (x : I) (y : J) := (x,y) ∈ U
  have count : U.card ≤ ∑ x : I, (nbr univ R x).card := by
    rw [← card_sigma]
    apply card_le_card_of_injOn (fun p : I × J ↦ (⟨p.1,p.2⟩ : Σ _ : I, J))
    · intro p hp; exact mem_sigma.mpr ⟨mem_univ _,mem_nbr.mpr ⟨mem_univ _,hp⟩⟩
    · intro p _ q _ eq; exact Prod.ext (congrArg Sigma.fst eq) (congrArg (fun u : Σ _ : I, J ↦ u.2) eq)
  obtain ⟨P,_,big,ok⟩ := popular univ univ R (card_univ.le) (card_univ.le) (mass.trans_le (Nat.mul_le_mul_left _ count))
  obtain ⟨f,hf⟩ := choose_in N P (Nat.lt_of_mul_lt_mul_left (room.trans_lt big)).le
  exact ⟨f,fun i ↦ ok _ (hf i)⟩

private def twigMap {I J : Type} {b d u v : ℕ} (f : I ↪ J) (g : I → Fin b ↪ Fin u)
    (k : I → Fin b → Fin d ↪ Fin v) : TwigPos I b d ↪ TwigPos J u v where
  toFun
    | (i,none) => (f i,none)
    | (i,some (j,none)) => (f i,some (g i j,none))
    | (i,some (j,some l)) => (f i,some (g i j,some (k i j l)))
  inj' := by
    rintro ⟨i,p⟩ ⟨i',p'⟩ eq
    have fst : f i = f i' := by cases p <;> cases p' <;> grind [Prod.ext_iff] 
    obtain rfl := f.injective fst
    rcases p with _|⟨j,_|l⟩ <;> rcases p' with _|⟨j',_|l'⟩ <;> simp_all only [Prod.mk.injEq,
      Option.some.injEq,reduceCtorEq, Function.Embedding.apply_eq_iff_eq,true_and,and_true]
    obtain ⟨rfl,he⟩ := eq; exact (k i j).injective he

/-- Dense leaf patterns contain as many groups, branches per group and
ports per branch as requested. Choices of lower indices depend on their
parents, but underlying names in the retained drawing stay distinct. -/
lemma trim [Fintype N] {p A : ℕ} (W : Twigs G (Fin p) p p) (T : Finset (Fin p × Fin p × Fin p))
    (mass : p*(p*p) < A*T.card) (groups : (2*A)*Fintype.card N ≤ p)
    (branches : (2*(2*A))*b ≤ p) (leaves : (2*(2*A))*d ≤ p) :
    ∃ Z : Twigs G N b d, ∀ i j l, ∃ v ∈ T, Z.leaf i j l = W.leaf v.1 v.2.1 v.2.2 := by
  classical
  obtain ⟨f,hf⟩ := rows N T (by simpa using mass) (by simpa using groups)
  let U (i : N) := nbr univ (fun x y ↦ (x,y) ∈ T) (f i)
  have hr (i : N) := rows (Fin b) (U i) (by simpa only [U,Fintype.card_prod] using hf i) (by simpa using branches)
  choose g hg using hr
  have get (i : N) (j : Fin b) : ∃ k : Fin d ↪ Fin p, ∀ l, (f i,g i j,k l) ∈ T := by
    let F := nbr univ (fun x y ↦ (x,y) ∈ U i) (g i j)
    have size : (2*(2*A))*d < (2*(2*A))*F.card := leaves.trans_lt (by simpa only [Fintype.card_fin] using hg i j)
    obtain ⟨k,hk⟩ := choose_in (Fin d) F (by simpa using (Nat.lt_of_mul_lt_mul_left size).le)
    exact ⟨k,fun l ↦ (mem_nbr.mp (mem_nbr.mp (hk l)).2).2⟩
  choose k hk using get
  exact ⟨⟨(twigMap f g k).trans W.name,fun i j ↦ W.stem _ _,fun i j l ↦ W.tip _ _ _⟩,
    fun i j l ↦ ⟨_,hk i j l,rfl⟩⟩

end Erdos571.Local.Pool
