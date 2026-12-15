import Submission.Code
import Submission.Section
import Submission.Digits

/-! # Lifting a matching of common routes to a map of padded edges -/
namespace Erdos66.Book
open Finset
noncomputable section

variable {B : Book} {q : Params} {a b : ℕ} {τ u : Table} {p f : Bool} {n n' x y : ℤ}

private lemma test_mark : B.test τ (some f) a b n x ↔
    B.pair τ a b n x ∧ B.mark τ f a b n x := by
  cases f <;> rfl

private def routeRep (B : Book) (a b : ℕ) (x : ℤ) : ℤ := x % B.moduli (B.common a b)

private lemma routeRep_self (hx : x ∈ B.routes τ f a b n) : B.routeRep a b x = x := by
  simp only [routes, paths, Ctr, mem_filter, mem_Ico] at hx
  exact Int.emod_eq_of_lt hx.1.1.1 hx.1.1.2

/-- The common digits determine both the tests defining a route and its whole record. -/
private lemma route_data (h : B.Aligned a b) (τ u : Table) (f : Bool) (n x : ℤ) :
    (B.routeRep a b x ∈ B.routes τ f a b n ↔ B.joint τ a b n x ∧ B.mark τ f a b n x) ∧
    B.record τ u a b n x = B.record τ u a b n (B.routeRep a b x) := by
  have hx : B.Same (B.common a b) x (B.routeRep a b x) :=
    (B.same_iff _ _ _).mpr (Int.emod_emod _ _).symm
  have hy := hx.sub_right n
  have ha (i : ℕ) := hx.mono ((h.inputs_left i).trans (filter_subset ..))
  have hb (i : ℕ) := hy.mono ((h.inputs_right i).trans (filter_subset ..))
  constructor
  · have hj : B.joint τ a b n x ↔ B.joint τ a b n (B.routeRep a b x) := by
      refine forall_congr' fun i ↦ forall_congr' fun hi ↦ ?_
      simp only [passes, (ha i).digit τ (hx i hi), (hb i).digit τ (hy i hi)]
    have he : B.exceptional τ a b n x ↔ B.exceptional τ a b n (B.routeRep a b x) := by
      refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
      simp only [collide, (ha i).digit τ (hx i hi), (hb i).digit τ (hy i hi)]
    have hp := Int.natCast_pos.mpr (B.moduli_pos (B.common a b))
    have hr : B.routeRep a b x ∈ Ico 0 (B.moduli (B.common a b) : ℤ) :=
      mem_Ico.mpr ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
    simp only [routes, paths, Ctr, mem_filter, hr, true_and, hj, mark, he]
  · funext i
    by_cases hi : i ∈ B.common a b
    · simp only [record, if_pos hi, (ha i).tag τ u (hx i hi), (hb i).tag τ u (hy i hi),
        delta, B.part_same a i (hx i hi), B.part_same b i (hy i hi)]
    · simp only [record, if_neg hi]

/-- Replace just the common digits, keeping all the digits below them and the
high coordinate above them. -/
private lemma splice (h : B.Aligned a b) (x r : ℤ) :
    ∃ y, B.low b x = B.low b y ∧ B.high a x = B.high a y ∧ B.Same (B.common a b) y r := by
  obtain ⟨z, hz⟩ := B.crt (range (B.hi a)) fun i ↦ if i < B.lo b then x else r
  obtain ⟨hy, hh⟩ := B.realize a z (B.high a x)
  refine ⟨_, (B.low_eq _ _ _).mpr ?_, hh.symm, ?_⟩
  · intro i hi
    have hi' := mem_range.mpr ((mem_range.mp hi).trans_le h.gap)
    rw [hy i hi', hz i hi', if_pos (mem_range.mp hi)]
  · intro i hi
    obtain ⟨hl, hu⟩ := mem_Ico.mp hi
    rw [hy i (mem_range.mpr hu), hz i (mem_range.mpr hu), if_neg (not_lt.mpr hl)]

/-- Outside `I` the shift is disabled, so unchanged residues suffice for both
eligibility and the remaining tags. -/
private lemma move_endpoint {I : Finset ℕ} (hlive : B.live a ⊆ I)
    (hl : B.low a x = B.low a y) (hh : B.high a x = B.high a y)
    (hd : B.Same (B.active a \ I) x y) (hx : B.eligible τ a x)
    (hc : ∀ i ∈ I, B.passes τ a i y ∧ B.tag τ u a i x = B.tag τ u a i y) :
    B.eligible τ a y ∧ B.key τ u a x = B.key τ u a y := by
  have ha (i : ℕ) (hi : i ∈ B.active a) :
      B.passes τ a i y ∧ B.tag τ u a i x = B.tag τ u a i y := by
    by_cases hm : i ∈ I
    · exact hc i hm
    have hn : i ∉ B.live a := fun h ↦ hm (hlive h)
    have hs := hd i (mem_sdiff.mpr ⟨hi, hm⟩)
    have he : B.digit τ a i x = B.digit τ a i y := by
      simp only [digit, shiftAt, if_neg hn, hs]
    refine ⟨?_, ?_⟩
    · rw [passes, ← he]
      exact hx i hi
    · simp only [tag, urn, he, hs]
  have ht : B.tags τ u a x = B.tags τ u a y := by
    funext i
    by_cases hi : i ∈ B.active a
    · simp only [tags, if_pos hi, (ha i hi).2]
    · simp only [tags, if_neg hi]
  exact ⟨fun i hi ↦ (ha i hi).1, by simp only [key, hl, hh, ht]⟩

/-- Transport supplies the other endpoint's coordinates. The common part of
each key comes from the record, and the unshared part from unchanged digits. -/
private lemma move_pair (h : B.Aligned a b) (ht : B.Transport q a b)
    (he : B.header b n = B.header b n') (hx : B.pair τ a b n x)
    (hl : B.low b x = B.low b y) (hh : B.high a x = B.high a y)
    (hj : B.joint τ a b n' y) (hr : B.record τ u a b n x = B.record τ u a b n' y) :
    B.high b (n-x) = B.high b (n'-y) ∧ B.pair τ a b n' y ∧
    B.key τ u a x = B.key τ u a y ∧ B.key τ u b (n-x) = B.key τ u b (n'-y) := by
  have recs (i : ℕ) (hi : i ∈ B.common a b) :
      B.tag τ u a i x = B.tag τ u a i y ∧ B.tag τ u b i (n-x) = B.tag τ u b i (n'-y) ∧
      B.delta a b i n x = B.delta a b i n' y := by
    simpa only [record, if_pos hi, Prod.mk.injEq] using congrFun hr i
  obtain ⟨hhb, hlb, hdb⟩ := ht.move n n' x y he hl hh fun i hi ↦ (recs i hi).2.2
  have hlo := (B.low_eq b x y).mp hl
  have hla := (B.low_eq a x y).mpr (hlo.mono (range_mono h.lo))
  have hda : B.Same (B.active a \ B.common a b) x y := by
    apply hlo.mono
    intro i hi
    obtain ⟨hi, hn⟩ := mem_sdiff.mp hi
    exact mem_range.mpr (lt_of_not_ge fun hle ↦ hn (mem_Ico.mpr ⟨hle, (mem_Ico.mp hi).2⟩))
  have ha : B.live a ⊆ B.common a b := Ico_subset_Ico h.left (Nat.sub_le _ _)
  have hb : B.live b ⊆ B.common a b :=
    Ico_subset_Ico (Nat.le_succ _) (Nat.sub_le_iff_le_add.mpr h.right)
  obtain ⟨ea, ka⟩ := move_endpoint ha hla hh hda hx.1 fun i hi ↦ ⟨(hj i hi).1, (recs i hi).1⟩
  obtain ⟨eb, kb⟩ := move_endpoint hb hlb hhb hdb hx.2 fun i hi ↦ ⟨(hj i hi).2, (recs i hi).2.1⟩
  exact ⟨hhb, ⟨ea, eb⟩, ka, kb⟩

private lemma move_gate (hs : B.Sites q b) (hc : q.Close a b) (hh : B.high a x = B.high a y)
    (hx : x ∈ B.gate q (some p) a) : y ∈ B.gate q (some p) a := by
  have hpad := pad_iff (hs.zone a hc (some p)).close q.hd.le p
  apply (hpad y).mpr
  simpa only [rounded, hh] using (hpad x).mp hx

/-- The route, together with the two coordinates kept by `splice`, determines `x`. -/
private lemma routeRep_inj (hl : B.low b x = B.low b y) (hh : B.high a x = B.high a y)
    (hr : B.routeRep a b x = B.routeRep a b y) : x = y := by
  refine B.high_inj a ?_ hh
  intro i hi
  rcases lt_or_ge i (B.lo b) with hlt | hge
  · exact (B.low_eq b x y).mp hl i (mem_range.mpr hlt)
  · exact (B.same_iff (B.common a b) x y).mpr hr i (mem_Ico.mpr ⟨hge, mem_range.mp hi⟩)

/-- A matching of routes for equal headers lifts to an injection on each line. -/
theorem move_line {B : Book} {q : Params} {a b : ℕ}
    (h : B.Adjacent q a b) (hs : B.Sites q b) (ht : B.Transport q a b)
    {τ u : Table} {p f : Bool} {n n' : ℤ}
    (he : B.header b n = B.header b n') (hm : B.Matched τ u f a b n n') (i j : Key) :
    B.line τ u q (some p) (some f) a b n i j ≤ B.line τ u q (some p) (some f) a b n' i j := by
  classical
  obtain ⟨r, hr, hinj⟩ := hm
  have data := route_data h.toAligned τ u f
  have route {x : ℤ} (hx : B.test τ (some f) a b n x) :
      B.routeRep a b x ∈ B.routes τ f a b n :=
    (data n x).1.mpr ⟨pair_joint h.win hx.1, (test_mark.mp hx).2⟩
  choose g hl hh hd using fun x ↦ splice h.toAligned x (r (B.routeRep a b x))
  have hg {x : ℤ} (hx : B.test τ (some f) a b n x) :
      B.routeRep a b (g x) = r (B.routeRep a b x) :=
    ((B.same_iff _ _ _).mp (hd x)).trans (routeRep_self (hr _ (route hx)).1)
  unfold line
  refine Nat.mul_le_mul_left _ (card_le_card_of_injOn g ?_ ?_)
  · intro x hx
    obtain ⟨hedge, hka, hkb⟩ := mem_filter.mp hx
    obtain ⟨hc, hx⟩ := mem_filter.mp hedge
    obtain ⟨hxa, hxb⟩ := mem_cells.mp hc
    obtain ⟨hr', hrc⟩ := hr _ (route hx)
    rw [← hg hx] at hr' hrc
    obtain ⟨hj, hmark⟩ := (data n' (g x)).1.mp hr'
    have hrec := (data n x).2.trans (hrc.trans (data n' (g x)).2.symm)
    obtain ⟨hhb, hp, ka, kb⟩ := move_pair h.toAligned ht he hx.1 (hl x) (hh x) hj hrec
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_cells.mpr
      ⟨move_gate hs h.close (hh x) hxa, move_gate hs (q.refl b) hhb hxb⟩,
      test_mark.mpr ⟨hp, hmark⟩⟩, ka.symm.trans hka, kb.symm.trans hkb⟩
  · intro x hx y hy hxy
    have tx := (mem_filter.mp (mem_filter.mp hx).1).2
    have ty := (mem_filter.mp (mem_filter.mp hy).1).2
    refine routeRep_inj ?_ ?_ (hinj (route tx) (route ty) ?_)
    · rw [hl x, hl y, hxy]
    · rw [hh x, hh y, hxy]
    · rw [← hg tx, ← hg ty, hxy]

end
end Erdos66.Book
