import Submission.Transitions
import Submission.AssembleLinks

/-!
# One-step offers from rich links to a star

Split the child leaves into `m'` output candidates and `c` terminal tips. After a
thinning of the candidates is requested, route all links with their interiors outside
both the selected parent fan and the **whole** child fan, including unused candidates.
-/

namespace Erdos571.Spine

open SimpleGraph Finset Function Erdos571.SP

/-- Static taboo plus room to avoid the paths already chosen by `SP.packRich`.
Only the selected `t` leaves of the parent count, not its original buffer size. -/
def offerBudget (k c t m' Z : ℕ) : ℕ :=
  Z + (t+1) + (m'+c+1) + Fintype.card (Link 1 c t) * (k+1)

variable {V : Type*} {m n t c m' : ℕ}

private theorem fanMem (A : Fan V m) (v : V) :
    v ∈ A.verts ↔ v = A.hub ∨ ∃ l, A.leaf l = v := by
  classical
  simp only [Fan.verts, mem_insert, mem_image, mem_univ, true_and]

private theorem fanCard (A : Fan V m) : A.verts.card ≤ m + 1 := by
  classical
  exact (card_insert_le ..).trans (Nat.add_le_add_right
    (card_image_le.trans_eq (Fintype.card_fin m)) 1)

private theorem pickSubset (A : Fan V m) (g : Fin t ↪ Fin m) : (A.pick g).verts ⊆ A.verts := by
  intro v hv
  rcases (fanMem _ _).mp hv with h | ⟨l, h⟩
  · exact (fanMem _ _).mpr (.inl h)
  · exact (fanMem _ _).mpr (.inr ⟨g l, h⟩)

/-- `none` is the hub and `some i` is the `i`th leaf. -/
private def point (A : Fan V m) : Option (Fin m) ↪ V where
  toFun
    | none => A.hub
    | some l => A.leaf l
  inj' := by
    rintro (_ | a) (_ | b) h
    · rfl
    · exact (A.hub_ne b h).elim
    · exact (A.hub_ne a h.symm).elim
    · exact congrArg some (A.leaf.injective h)

private theorem pointMem (A : Fan V m) (a : Option (Fin m)) : point A a ∈ A.verts := by
  cases a with
  | none => exact (fanMem ..).mpr (.inl rfl)
  | some l => exact (fanMem ..).mpr (.inr ⟨l, rfl⟩)

private def twoFans (A : Fan V m) (S : Fan V n) (hAS : Disjoint A.verts S.verts) :
    Option (Fin m) ⊕ Option (Fin n) ↪ V where
  toFun := Sum.elim (point A) (point S)
  inj' := by
    have ne (a b) : point A a ≠ point S b := fun he =>
      disjoint_left.mp hAS (pointMem A a) (he ▸ pointMem S b)
    rintro (a | a) (b | b) he
    · exact congrArg Sum.inl ((point A).injective he)
    · exact (ne _ _ he).elim
    · exact (ne _ _ he.symm).elim
    · exact congrArg Sum.inr ((point S).injective he)

/-- Formal slots in the two fans. The two types of child leaf slot are disjoint. -/
private def slots : Node 1 c t ↪ Option (Fin t) ⊕ Option (Fin t ⊕ Fin c) := by
  let encode : Node 1 c t → Option (Fin t) ⊕ Option (Fin t ⊕ Fin c)
    | .hub i => if i = 0 then .inl none else .inr none
    | .main i l => if i = 0 then .inl (some l) else .inr (some (.inl l))
    | .tip _ d => .inr (some (.inr d))
  let decode : Option (Fin t) ⊕ Option (Fin t ⊕ Fin c) → Node 1 c t
    | .inl none => .hub 0
    | .inl (some l) => .main 0 l
    | .inr none => .hub 1
    | .inr (some (.inl l)) => .main 1 l
    | .inr (some (.inr d)) => .tip 0 d
  refine ⟨encode, LeftInverse.injective (f := encode) (g := decode) ?_⟩
  rintro (i | ⟨i, l⟩ | ⟨i, d⟩) <;> fin_cases i <;> rfl

private def oneLabel (A : Fan V t) (S : Fan V (m'+c)) (hAS : Disjoint A.verts S.verts)
    (f : Fin t ↪ Fin m') : Node 1 c t ↪ V :=
  let child := (f.sumMap (Function.Embedding.refl (Fin c))).trans finSumFinEquiv.toEmbedding
  (slots.trans ((Function.Embedding.refl _).sumMap child.optionMap)).trans (twoFans A S hAS)

private theorem tipNotOutput (S : Fan V (m'+c)) (d : Fin c) :
    S.leaf (Fin.natAdd m' d) ∉ (S.pick (Fin.castAddEmb c)).verts := by
  intro hv
  rcases (fanMem _ _).mp hv with hh | ⟨z, hz⟩
  · exact S.hub_ne _ hh.symm
  · have he := congrArg Fin.val (S.leaf.injective hz)
    change z.val = m' + d.val at he
    omega

private theorem stripMem {G : SimpleGraph V} {k r : ℕ} (P : Strip G k r c t) (v : V) :
    v ∈ P.verts ↔ (∃ a, P.g a = v) ∨ ∃ e, v ∈ (P.paths.path e).inside := by
  classical
  simp only [Strip.verts, mem_union, mem_image, mem_biUnion, mem_univ, true_and]

/-- A rich link from every selected parent leaf to every leaf of a disjoint child star
suffices to offer one row, uniformly over the thinning of its output candidates. This
version uses the supplied equality decision for `W ∪ A.verts` (e.g. on `Fin N`). -/
theorem offers_of_rich_star_of_decidableEq {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {M m' c t k Z : ℕ}
    (A : Fan V M) (W : Finset V) (g : Fin t ↪ Fin M) (S : Fan V (m'+c))
    (hA : A.fits G) (hAW : Disjoint A.verts W) (hSW : Disjoint S.verts (W ∪ A.verts))
    (hS : S.fits G) (hW : W.card ≤ Z)
    (hr : ∀ l z, Rich G k (offerBudget k c t m' Z) (A.leaf (g l)) (S.leaf z)) :
    Offers G k 1 c t A (S.pick (Fin.castAddEmb (n := m') c)) W := by
  classical
  intro f
  let A₀ := A.pick g
  let B := S.pick (Fin.castAddEmb (n := m') c)
  have hAS : Disjoint A₀.verts S.verts :=
    (disjoint_union_right.mp hSW).2.symm.mono_left (pickSubset A g)
  have hBS : B.verts ⊆ S.verts := pickSubset S _
  let L := oneLabel A₀ S hAS f
  -- Every label belongs to exactly one of the parent, chosen output, or right-hand tips.
  have classify (a : Node 1 c t) : L a ∈ A₀.verts ∨ L a ∈ (B.pick f).verts ∨
      L a ∈ S.verts ∧ L a ∉ B.verts := by
    cases a with
    | hub i =>
      fin_cases i
      · exact .inl (pointMem A₀ none)
      · exact .inr (.inl (pointMem (B.pick f) none))
    | main i l =>
      fin_cases i
      · exact .inl (pointMem A₀ (some l))
      · exact .inr (.inl (pointMem (B.pick f) (some l)))
    | tip i d => exact .inr (.inr ⟨pointMem S (some (Fin.natAdd m' d)), tipNotOutput S d⟩)
  have side (a) : L a ∈ A₀.verts ∨ L a ∈ S.verts := by
    rcases classify a with h | h | h
    · exact .inl h
    · exact .inr (hBS (pickSubset B f h))
    · exact .inr h.1
  let T := W ∪ A₀.verts ∪ S.verts
  have wT : W ⊆ T := subset_union_left.trans subset_union_left
  have sT : S.verts ⊆ T := subset_union_right
  have labelT (a) : L a ∈ T := (side a).elim
    (fun ha => mem_union_left _ (mem_union_right _ ha)) (fun hs => sT hs)
  have hc : T.card ≤ Z + (t+1) + (m'+c+1) :=
    (card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
      (Nat.add_le_add hW (fanCard A₀))) (fanCard S))
  have rich (e : Link 1 c t) : Rich G k (offerBudget k c t m' Z) (L e.src) (L e.dst) := by
    cases e with
    | spine i l => fin_cases i; exact hr l ((f l).castAdd c)
    | arm i d l => fin_cases i; exact hr l (Fin.natAdd m' d)
  obtain ⟨K⟩ := packRich T (Nat.add_le_add_right hc _) rich
  let P : Strip G k 1 c t := {
    g := L
    adj := by intro i l; fin_cases i; exact hA (g l); exact hS ((f l).castAdd c)
    paths := {
      path := K.path, start := K.start, finish := K.finish, sep := K.sep
      fresh := fun e a he => disjoint_left.mp (K.free e) he (labelT a) } }
  refine ⟨g, P, rfl, rfl, disjoint_left.mpr ?_, ?_⟩
  · intro v hv hw
    rcases (stripMem P _).mp hv with ⟨a, rfl⟩ | ⟨e, he⟩
    · rcases side a with ha | hs
      · exact disjoint_left.mp hAW (pickSubset A g ha) hw
      · exact disjoint_left.mp (disjoint_union_right.mp hSW).1 hs hw
    · exact disjoint_left.mp (K.free e) he (wT hw)
  · intro v hv hb
    rcases (stripMem P _).mp hv with ⟨a, rfl⟩ | ⟨e, he⟩
    · rcases classify a with ha | hout | htip
      · exact (disjoint_left.mp hAS ha (hBS hb)).elim
      · exact hout
      · exact (htip.2 hb).elim
    · exact (disjoint_left.mp (K.free e) he (sT (hBS hb))).elim

open scoped Classical in
/-- A rich link from every selected parent leaf to every leaf of a disjoint child star
suffices to offer one row, uniformly over the thinning of its output candidates. -/
theorem offers_of_rich_star {V : Type*} [Fintype V] {G : SimpleGraph V} {M m' c t k Z : ℕ}
    (A : Fan V M) (W : Finset V) (g : Fin t ↪ Fin M) (S : Fan V (m'+c))
    (hA : A.fits G) (hAW : Disjoint A.verts W) (hSW : Disjoint S.verts (W ∪ A.verts))
    (hS : S.fits G) (hW : W.card ≤ Z)
    (hr : ∀ l z, Rich G k (offerBudget k c t m' Z) (A.leaf (g l)) (S.leaf z)) :
    Offers G k 1 c t A (S.pick (Fin.castAddEmb (n := m') c)) W :=
  offers_of_rich_star_of_decidableEq A W g S hA hAW hSW hS hW hr

end Erdos571.Spine
