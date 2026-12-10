import Submission.RTTrace

/-! Allocate each use of an unordered group row to a reserved edge. -/
namespace EG184.RT
open Finset

variable {P : Finset (List ℕ)} {I : Finset ℕ} {g : ℕ → ℕ}

abbrev Family (P : Finset (List ℕ)) (g : ℕ → ℕ) (I : Finset ℕ) :=
  (p : ↥P) → Trace g I p.val

def key (T : Family P g I) (p : ↥P) (i : ℕ) := s((T p).lab i, (T p).lab (i+1))

structure Links (T : Family P g I) (F : Edges) where
  left : ↥P → ℕ → ℕ
  right : ↥P → ℕ → ℕ
  allowed : ∀ p i, i < (T p).n → s(left p i,right p i) ∈ F
  src : ∀ p i, i < (T p).n → g (left p i) = (T p).lab i
  dst : ∀ p i, i < (T p).n → g (right p i) = (T p).lab (i+1)
  unique : ∀ {p q i j}, i < (T p).n → j < (T q).n →
    s(left p i,right p i) = s(left q j,right q j) → p = q

private theorem orient (e : Sym2 ℕ) {i j : ℕ} (h : Sym2.map g e = s(i,j)) :
    ∃ a b, s(a,b) = e ∧ g a = i ∧ g b = j := by
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.eq_iff.mp h with h | h
    · exact ⟨a,b,rfl,h⟩
    · exact ⟨b,a,Sym2.eq_swap,h.2,h.1⟩

theorem allocate {V X : Finset ℕ} {E : Edges} {t : ℕ} (R : Reserve V X E g t)
    (pack : PathPack R.A (ind R.A E) P) (T : Family P g I) : Nonempty (Links T R.F) := by
  classical
  let users (z : Sym2 ℕ) := univ.filter (fun p : ↥P => ∃ i < (T p).n, key T p i = z)
  let fiber (z : Sym2 ℕ) (U : Edges) := U.filter fun e => Sym2.map g e = z
  have card_bound (z : Sym2 ℕ) : (users z).card ≤ (fiber z R.F).card := by
    have hc₁ : (users z).card ≤ 2 * R.A.card :=
      (card_le_card (subset_univ _)).trans (by simpa using pack.count)
    have witness (p : ↥(users z)) : ∃ e ∈ pe p.val.val, Sym2.map g e = z := by
      obtain ⟨i,hi,hz⟩ := (mem_filter.mp p.2).2
      obtain ⟨e,he,h⟩ := mem_image.mp ((T p.val).cross i hi)
      exact ⟨e,he,h.trans hz⟩
    choose w hw hrow using witness
    have hw' (p : ↥(users z)) : w p ∈ fiber z (ind R.A E) := mem_filter.mpr
      ⟨pack.edges (mem_biUnion.mpr ⟨_,p.val.property,hw p⟩), hrow p⟩
    let f (p : ↥(users z)) : ↥(fiber z (ind R.A E)) := ⟨w p,hw' p⟩
    have hf : Function.Injective f := by
      intro p q he
      have he' : w p = w q := congrArg Subtype.val he
      by_contra hne
      have hdiff : p.val.val ≠ q.val.val := fun h => hne (Subtype.ext (Subtype.ext h))
      exact disjoint_left.mp (pack.disjoint p.val.property q.val.property hdiff) (hw p) (he' ▸ hw q)
    have hc₂ : (users z).card ≤ (fiber z (ind R.A E)).card := by simpa using Fintype.card_le_of_injective f hf
    rcases (users z).eq_empty_or_nonempty with hh | ⟨p,hp⟩
    · simp [hh]
    obtain ⟨i,hi,rfl⟩ := (mem_filter.mp hp).2
    have hne : (T p).lab i ≠ (T p).lab (i+1) := fun he => by
      have := (T p).inj hi.le hi he; omega
    exact (le_min hc₁ hc₂).trans (R.capacity _ _ hne)
  let emb (z : Sym2 ℕ) : ↥(users z) ↪ ↥(fiber z R.F) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using card_bound z))
  have umem (p : ↥P) (i : ℕ) (hi : i < (T p).n) : p ∈ users (key T p i) :=
    mem_filter.mpr ⟨mem_univ _, i, hi, rfl⟩
  let spare (p : ↥P) (i : ℕ) := if h : i < (T p).n then
      (emb (key T p i) ⟨p,umem p i h⟩).val else s(0,0)
  have spec (p : ↥P) (i : ℕ) (hi : i < (T p).n) :
      spare p i ∈ R.F ∧ Sym2.map g (spare p i) = key T p i := by
    simp only [spare,dif_pos hi]
    exact mem_filter.mp (emb _ ⟨p,umem p i hi⟩).property
  have compare {z w : Sym2 ℕ} (hz : z = w) {u : ↥(users z)} {v : ↥(users w)}
      (he : (emb z u).val = (emb w v).val) : u.val = v.val := by
    subst w; exact congrArg Subtype.val ((emb z).injective (Subtype.ext he))
  have separate {p q : ↥P} {i j : ℕ} (hi : i < (T p).n) (hj : j < (T q).n)
      (he : spare p i = spare q j) : p = q := by
    have hz := ((spec p i hi).2.symm.trans (congrArg (Sym2.map g) he)).trans (spec q j hj).2
    exact compare hz (u := ⟨p,umem p i hi⟩) (v := ⟨q,umem q j hj⟩) (by simpa [spare,hi,hj] using he)
  have ex (p : ↥P) (i : ℕ) : ∃ a b, i < (T p).n → s(a,b) = spare p i ∧
        g a = (T p).lab i ∧ g b = (T p).lab (i+1) := by
    by_cases hi : i < (T p).n
    · obtain ⟨a,b,h⟩ := orient _ (spec p i hi).2
      exact ⟨a,b,fun _ => h⟩
    · exact ⟨0,0,fun h => (hi h).elim⟩
  choose left right h using ex
  refine ⟨⟨left,right,fun p i hi => (h p i hi).1 ▸ (spec p i hi).1,
    fun p i hi => (h p i hi).2.1, fun p i hi => (h p i hi).2.2, ?_⟩⟩
  intro p q i j hi hj he
  exact separate hi hj (((h p i hi).1.symm.trans he).trans (h q j hj).1)

end EG184.RT
