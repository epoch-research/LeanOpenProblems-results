import Submission.ESSmallReduction
import Mathlib.Data.Nat.Choose.Basic

/-!
# An upper bound from putting a hull vertex first

In the rooted angular labeling, a positive chain of length `n-1` in
the tail can be completed by the root. A negative chain of length `n`
already gives the required polygon. We use the cups/caps recurrence for
Boolean triple labels; nonconsecutive triples inherit the chain's sign by
the packet property.
-/

namespace ES107Small
namespace RootBound

/-- A chain given by its `k` entries, with consecutive bends of one sign. -/
structure Walk {N : ℕ} (s : Table N) (sign : Bool) (P : Finset (Fin N)) (k : ℕ) where
  pt : ℕ → Fin N
  mem : ∀ i, i < k → pt i ∈ P
  inc : ∀ i, i+1 < k → pt i < pt (i+1)
  bend : ∀ i, i+2 < k → s (pt i) (pt (i+1)) (pt (i+2)) = sign

variable {N : ℕ} {s : Table N} {b : Bool} {P Q : Finset (Fin N)} {m a c : ℕ}

private def Walk.weaken (C : Walk s b P m) (h : P ⊆ Q) : Walk s b Q m :=
  { C with mem := fun i hi => h (C.mem i hi) }

private def Walk.snoc (C : Walk s b P (m+2)) (z : Fin N) (hz : z ∈ P) (hx : C.pt (m+1) < z)
    (hs : s (C.pt m) (C.pt (m+1)) z = b) : Walk s b P (m+3) where
  pt i := if i=m+2 then z else C.pt i
  mem i hi := by split <;> first | exact hz | apply C.mem; omega
  inc i hi := by
    by_cases h : i=m+1
    · subst i; simpa using hx
    · simp only [if_neg (show i ≠ m+2 by omega), if_neg (show i+1 ≠ m+2 by omega)]
      exact C.inc i (by omega)
  bend i hi := by
    by_cases h : i=m
    · subst i; simpa using hs
    · simp only [if_neg (show i ≠ m+2 by omega), if_neg (show i+1 ≠ m+2 by omega),
        if_neg (show i+2 ≠ m+2 by omega)]
      exact C.bend i (by omega)

private def Walk.cons (C : Walk s b P (m+2)) (z : Fin N) (hz : z ∈ P) (hx : z < C.pt 0)
    (hs : s z (C.pt 0) (C.pt 1) = b) : Walk s b P (m+3) where
  pt i := i.casesOn z C.pt
  mem i hi := by cases i with | zero => exact hz | succ i => exact C.mem i (by omega)
  inc i hi := by cases i with | zero => exact hx | succ i => exact C.inc i (by omega)
  bend i hi := by cases i with | zero => exact hs | succ i => exact C.bend i (by omega)

private def pair (i j : Fin N) (hi : i ∈ P) (hj : j ∈ P) (h : i < j) : Walk s b P 2 where
  pt t := if t = 0 then i else j
  mem _ _ := by split <;> assumption
  inc t ht := by
    obtain rfl : t = 0 := by omega
    simpa using h
  bend _ ht := by omega

private theorem two (h : 1 < P.card) : Nonempty (Walk s b P 2) := by
  obtain ⟨i,hi,j,hj,hij⟩ := Finset.one_lt_card.mp h
  rcases lt_or_gt_of_ne hij with h|h
  · exact ⟨pair i j hi hj h⟩
  · exact ⟨pair j i hj hi h⟩

/-- The ordinary cups/caps count only needs a dichotomy on increasing triples. -/
theorem paths (s : Table N) (a c : ℕ) : ∀ P : Finset (Fin N), (a+c).choose a < P.card →
    Nonempty (Walk s true P (a+2)) ∨ Nonempty (Walk s false P (c+2)) := by
  classical
  induction a generalizing c with
  | zero => intro P h; exact Or.inl (two (by simpa using h))
  | succ a ih =>
    induction c with
    | zero => intro P h; exact Or.inr (two (by simpa using h))
    | succ c ihc =>
      intro P h
      let E (z : Fin N) : Prop := ∃ C : Walk s true P (a+2), C.pt (a+1) = z
      let R := P.filter E
      let L := P.filter (fun z => ¬ E z)
      have hr : R ⊆ P := Finset.filter_subset ..
      have hl : L ⊆ P := Finset.filter_subset ..
      have hcard : R.card + L.card = P.card := Finset.card_filter_add_card_filter_not E
      have hpas : (a+1+(c+1)).choose (a+1) =
          (a+(c+1)).choose a + (a+1+c).choose (a+1) := by
        rw [show a+1+(c+1) = a+(c+1)+1 by omega, Nat.choose_succ_succ',
          show a+1+c = a+(c+1) by omega]
      rw [hpas] at h
      by_cases hL : (a+(c+1)).choose a < L.card
      · rcases ih (c+1) L hL with ⟨⟨C⟩⟩ | ⟨⟨D⟩⟩
        · exact False.elim ((Finset.mem_filter.mp (C.mem (a+1) (by omega))).2 ⟨C.weaken hl, rfl⟩)
        · exact Or.inr ⟨D.weaken hl⟩
      · rcases ihc R (by omega) with ⟨⟨C⟩⟩ | ⟨⟨D⟩⟩
        · exact Or.inl ⟨C.weaken hr⟩
        · obtain ⟨C,he⟩ := (Finset.mem_filter.mp (D.mem 0 (by omega))).2
          have hz := D.mem 1 (by omega)
          cases ht : s (C.pt a) (D.pt 0) (D.pt 1) with
          | true => exact Or.inl ⟨C.snoc (D.pt 1) (hr hz) (he ▸ D.inc 0 (by omega)) (he ▸ ht)⟩
          | false => exact Or.inr ⟨(D.weaken hr).cons (C.pt a) (C.mem a (by omega))
              (by change C.pt a < D.pt 0; rw [← he]; exact C.inc a (by omega)) ht⟩

variable {k : ℕ}

private theorem Walk.strict (C : Walk s b P k) : StrictMonoOn C.pt (Set.Iio k) :=
  strictMonoOn_of_lt_add_one Set.ordConnected_Iio (fun i _ _ hi => C.inc i hi)

private theorem packet_trans {a b c d x : Bool} (h : Packet a b c d) (ha : a=x) (hd : d=x) :
    b = x ∧ c = x := by rcases h with ⟨h1,h2⟩ | h <;> simp_all

/-- Shortening an increasing homogeneous chain preserves its sign. -/
theorem Walk.triples (C : Walk s b P k) (hs : Signotope s) :
    ∀ ⦃i j l : ℕ⦄, i < j → j < l → l < k → s (C.pt i) (C.pt j) (C.pt l) = b := by
  have trans4 {i j l u : ℕ} (hij : i < j) (hjl : j < l) (hlu : l < u) (huk : u < k)
      (h : s (C.pt i) (C.pt j) (C.pt l) = b) (h' : s (C.pt j) (C.pt l) (C.pt u) = b) :
      s (C.pt i) (C.pt j) (C.pt u) = b ∧ s (C.pt i) (C.pt l) (C.pt u) = b := by
    have cmp {p q : ℕ} (hp : p < q) (hq : q < k) : C.pt p < C.pt q := C.strict (hp.trans hq) hq hp
    exact packet_trans (hs _ _ _ _ (cmp hij (by omega)) (cmp hjl (by omega)) (cmp hlu huk)) h h'
  suffices aux : ∀ d i j l, l-i=d → i<j → j<l → l<k → s (C.pt i) (C.pt j) (C.pt l) = b from
    fun i j l => aux (l-i) i j l rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro i j l he hij hjl hlk
    by_cases hj : i+1 < j
    · exact (trans4 (Nat.lt_succ_self i) hj hjl hlk
        (ih (j-i) (by omega) i (i+1) j rfl (by omega) hj (by omega))
        (ih (l-(i+1)) (by omega) (i+1) j l rfl hj hjl hlk)).2
    obtain rfl : j = i+1 := by omega
    by_cases hl : i+2 < l
    · exact (trans4 (Nat.lt_succ_self i) (Nat.lt_succ_self (i+1)) hl hlk (C.bend i (by omega))
        (ih (l-(i+1)) (by omega) (i+1) (i+2) l rfl (by omega) hl hlk)).1
    obtain rfl : l = i+2 := by omega
    exact C.bend i hlk

private theorem Walk.toSet (C : Walk s b P k) (hs : Signotope s) :
    ∃ S : Finset (Fin N), S.card = k ∧ S ⊆ P ∧ ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ S,
      i < j → j < l → s i j l = b := by
  let S := (Finset.range k).image C.pt
  have inj : Set.InjOn C.pt (Finset.range k : Finset ℕ) := by
    intro i hi j hj e
    exact C.strict.injOn (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) e
  refine ⟨S, (Finset.card_image_of_injOn inj).trans (Finset.card_range k), ?_, ?_⟩
  · exact Finset.image_subset_iff.mpr fun i hi => C.mem i (Finset.mem_range.mp hi)
  intro i hi j hj l hl hij hjl
  obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hi; obtain ⟨j,hj',rfl⟩ := Finset.mem_image.mp hj
  obtain ⟨l,hl',rfl⟩ := Finset.mem_image.mp hl
  exact C.triples hs ((C.strict.lt_iff_lt (Finset.mem_range.mp hi') (Finset.mem_range.mp hj')).mp hij)
    ((C.strict.lt_iff_lt (Finset.mem_range.mp hj') (Finset.mem_range.mp hl')).mp hjl) (Finset.mem_range.mp hl')

end RootBound
open RootBound

/-- Rooting at a hull vertex saves a budget unit in the positive-chain alternative. -/
theorem forces_rooted_choose (a : ℕ) : ForcesPolygon (a+3) ((a+(a+1)).choose a + 2) := by
  classical
  intro s hs hr
  let T : Finset (Fin ((a+(a+1)).choose a + 2)) := Finset.univ.erase 0
  have hT : T.card = (a+(a+1)).choose a + 1 := by simp [T]
  rcases paths s a (a+1) T (by omega) with ⟨⟨C⟩⟩ | ⟨⟨D⟩⟩
  · obtain ⟨S,hcard,hS,h⟩ := C.toSet hs
    have nz {i} (hi : i ∈ S) : i ≠ 0 := (Finset.mem_erase.mp (hS hi)).1
    refine ⟨insert 0 S, (Finset.card_insert_of_notMem (fun e => nz e rfl)).trans (by omega), ?_⟩
    intro i hi j hj k hk l hl hij hjk hkl
    have lift {x y z} (hx : x ∈ insert 0 S) (hy : y ∈ insert 0 S) (hz : z ∈ insert 0 S) (hxy : x < y) (hyz : y < z) : s x y z = true := by
      rcases Finset.mem_insert.mp hx with rfl|hx
      · exact hr _ y z rfl hxy hyz
      · rw [Finset.mem_insert] at hy hz
        exact h _ hx _ (hy.resolve_left (ne_of_gt ((Fin.zero_le _).trans_lt hxy))) _
          (hz.resolve_left (ne_of_gt ((Fin.zero_le _).trans_lt hyz))) hxy hyz
    exact ⟨(lift hi hj hk hij hjk).trans (lift hi hj hl hij (hjk.trans hkl)).symm,
      (lift hi hk hl (hij.trans hjk) hkl).trans (lift hj hk hl hjk hkl).symm⟩
  · obtain ⟨S,hcard,_,h⟩ := D.toSet hs
    refine ⟨S, hcard, ?_⟩
    intro i hi j hj k hk l hl hij hjk hkl
    exact ⟨(h _ hi _ hj _ hk hij hjk).trans (h _ hi _ hj _ hl hij (hjk.trans hkl)).symm,
      (h _ hi _ hk _ hl (hij.trans hjk) hkl).trans (h _ hj _ hk _ hl hjk hkl).symm⟩

end ES107Small
