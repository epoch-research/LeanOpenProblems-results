import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.WellFounded
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel

/-!
# Finite polynomial van der Waerden theorem

We use PET induction for polynomials over a commutative ring, evaluating at
positive natural numbers. A finite tuple of integer polynomials corresponds
via `Polynomial.piEquiv` to a polynomial over the product ring. The inner
induction builds fans of monochromatic petals, retaining finite sets of
possible centers and steps throughout.
-/

namespace Erdos172
namespace PolyRamsey

open Polynomial

noncomputable section

variable {R : Type} [CommRing R]

/-! ### The PET weight -/

open Classical in
/-- The set of distinct leading coefficients at a given degree. -/
def leads (F : Finset R[X]) (n : ℕ) : Finset R :=
  (F.filter fun p ↦ p.natDegree = n).image leadingCoeff

lemma mem_leads {F : Finset R[X]} {n : ℕ} {a : R} :
    a ∈ leads F n ↔ ∃ p ∈ F, p.natDegree = n ∧ p.leadingCoeff = a := by
  classical
  simp [leads, and_assoc]

open Classical in
lemma leads_erase_zero (F : Finset R[X]) {n : ℕ} (hn : 0 < n) :
    leads (F.erase 0) n = leads F n := by
  ext a
  rw [mem_leads, mem_leads]
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p, (Finset.mem_erase.mp hp).2, h⟩
  · rintro ⟨p, hp, hd, hl⟩
    exact ⟨p, Finset.mem_erase.mpr ⟨ne_zero_of_natDegree_gt (hn.trans_eq hd.symm), hp⟩, hd, hl⟩

/-- Coordinate `n` counts classes at degree `n+1`. Colex compares the
highest differing coordinate first, and is well-founded on `ℕ →₀ ℕ`. -/
def weight (F : Finset R[X]) : Colex (ℕ →₀ ℕ) :=
  toColex <| Finsupp.onFinset (F.image fun p ↦ p.natDegree - 1)
    (fun n ↦ (leads F (n + 1)).card) (by
      intro n hn
      obtain ⟨a, ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hn)
      obtain ⟨p, hp, hd, -⟩ := mem_leads.mp ha
      exact Finset.mem_image.mpr ⟨p, hp, by rw [hd, Nat.add_sub_cancel]⟩)

/-- Translate `p` by `e`, remove its new constant term, and subtract `q`. -/
def shiftSub (q p : R[X]) (e : ℕ) : R[X] :=
  taylor (e : R) p - C (p.eval (e : R)) - q

lemma eval_shiftSub (q p : R[X]) (e d : ℕ) :
    (shiftSub q p e).eval (d : R) =
      p.eval ((d + e : ℕ) : R) - p.eval (e : R) - q.eval (d : R) := by
  simp only [shiftSub, eval_sub, taylor_eval, eval_C, Nat.cast_add]

lemma shiftSub_coeff {q p : R[X]} (e : ℕ) (hp : 0 < p.natDegree) :
    (shiftSub q p e).coeff p.natDegree = p.leadingCoeff - q.coeff p.natDegree := by
  rw [shiftSub, coeff_sub, coeff_sub_eq_left_of_lt (by rwa [natDegree_C]),
    coeff_taylor_natDegree]

lemma shiftSub_le {q p : R[X]} (e : ℕ) (h : q.natDegree ≤ p.natDegree) :
    (shiftSub q p e).natDegree ≤ p.natDegree := by
  unfold shiftSub
  apply (natDegree_sub_le _ _).trans
  rw [natDegree_sub_C, natDegree_taylor, max_eq_left h]

lemma shiftSub_high {q p : R[X]} (e : ℕ) (h : q.natDegree < p.natDegree) :
    (shiftSub q p e).natDegree = p.natDegree ∧
    (shiftSub q p e).leadingCoeff = p.leadingCoeff := by
  have hd : (shiftSub q p e).natDegree = p.natDegree := by
    rw [shiftSub, natDegree_sub_eq_left_of_natDegree_lt (by
      rwa [natDegree_sub_C, natDegree_taylor]), natDegree_sub_C, natDegree_taylor]
  refine ⟨hd, ?_⟩
  rw [leadingCoeff, hd, shiftSub_coeff e (Nat.zero_le _ |>.trans_lt h),
    coeff_eq_zero_of_natDegree_lt h, sub_zero]

open Classical in
def reduceFam (F : Finset R[X]) (q : R[X]) (E : Finset ℕ) : Finset R[X] :=
  (F ×ˢ E).image fun pe ↦ shiftSub q pe.1 pe.2

lemma mem_reduceFam {F : Finset R[X]} {q u : R[X]} {E : Finset ℕ} :
    u ∈ reduceFam F q E ↔ ∃ p ∈ F, ∃ e ∈ E, shiftSub q p e = u := by
  classical
  simp [reduceFam, and_assoc]

variable {F : Finset R[X]} {q : R[X]} {E : Finset ℕ}

/-- Above the minimum degree all classes are preserved, independently of how
many shifts we use. -/
lemma leads_high (hmin : ∀ p ∈ F, q.natDegree ≤ p.natDegree) (hE : E.Nonempty)
    {n : ℕ} (hn : q.natDegree < n) :
    leads (reduceFam F q E) n = leads F n := by
  ext a
  rw [mem_leads, mem_leads]
  constructor
  · rintro ⟨u, hu, hd, hl⟩
    obtain ⟨p, hp, e, -, rfl⟩ := mem_reduceFam.mp hu
    have h := hn.trans_le (hd ▸ shiftSub_le e (hmin p hp))
    obtain ⟨hdeg, hlc⟩ := shiftSub_high e h
    exact ⟨p, hp, hdeg.symm.trans hd, hlc.symm.trans hl⟩
  · rintro ⟨p, hp, hd, hl⟩
    obtain ⟨e, he⟩ := hE
    obtain ⟨hdeg, hlc⟩ := shiftSub_high e (hn.trans_eq hd.symm)
    exact ⟨_, mem_reduceFam.mpr ⟨p, hp, e, he, rfl⟩, hdeg.trans hd, hlc.trans hl⟩

/-- At the minimum degree the class of `q` disappears; every surviving
coefficient comes from a different class by subtracting `q.leadingCoeff`. -/
lemma leads_min (hq : q ∈ F) (hqpos : 0 < q.natDegree)
    (hmin : ∀ p ∈ F, q.natDegree ≤ p.natDegree) :
    (leads (reduceFam F q E) q.natDegree).card < (leads F q.natDegree).card := by
  classical
  have hsub : leads (reduceFam F q E) q.natDegree ⊆
      ((leads F q.natDegree).erase q.leadingCoeff).image (· - q.leadingCoeff) := by
    intro a ha
    obtain ⟨u, hu, hd, rfl⟩ := mem_leads.mp ha
    obtain ⟨p, hp, e, -, rfl⟩ := mem_reduceFam.mp hu
    have hdeg : p.natDegree = q.natDegree := by
      rcases (hmin p hp).eq_or_lt with he | hlt
      · exact he.symm
      · exact (shiftSub_high e hlt).1.symm.trans hd
    have hlc : (shiftSub q p e).leadingCoeff = p.leadingCoeff - q.leadingCoeff := by
      rw [leadingCoeff, hd, ← hdeg, shiftSub_coeff e (hqpos.trans_eq hdeg.symm),
        hdeg, coeff_natDegree]
    have hne : p.leadingCoeff ≠ q.leadingCoeff := by
      intro he
      apply leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hqpos.trans_eq hd.symm))
      rw [hlc, he, sub_self]
    exact Finset.mem_image.mpr ⟨p.leadingCoeff, Finset.mem_erase.mpr
      ⟨hne, mem_leads.mpr ⟨p, hp, hdeg, rfl⟩⟩, hlc.symm⟩
  apply (Finset.card_le_card hsub).trans_lt
  apply Finset.card_image_le.trans_lt
  exact Finset.card_erase_lt_of_mem (mem_leads.mpr ⟨q, hq, rfl, rfl⟩)

open Classical in
lemma weight_lt (hq : q ∈ F) (hqpos : 0 < q.natDegree)
    (hmin : ∀ p ∈ F, q.natDegree ≤ p.natDegree) (hE : E.Nonempty) :
    weight ((reduceFam F q E).erase 0) < weight F := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hqpos.ne'
  refine Finsupp.Colex.lt_iff.mpr ⟨m, ?_, ?_⟩
  · intro j hj
    change (leads _ (j + 1)).card = (leads F (j + 1)).card
    rw [leads_erase_zero _ (Nat.succ_pos _), leads_high hmin hE (by omega)]
  · change (leads _ (m + 1)).card < (leads F (m + 1)).card
    rw [leads_erase_zero _ (Nat.succ_pos _)]
    simpa only [hm, Nat.succ_eq_add_one] using leads_min (E := E) hq hqpos hmin

/-! ### Building a fan with finitely many possible witnesses -/

variable {K : Type}

/-- One step in `D` makes all the translates from `a` have color `k`.
If `k = c a` this is a full solution. -/
def Petal (F : Finset R[X]) (c : R → K) (a : R) (D : Finset ℕ) (k : K) : Prop :=
  ∃ d ∈ D, 0 < d ∧ ∀ p ∈ F, c (a + p.eval (d : R)) = k

/-- For each finite palette there are finite sets of candidate centers and steps. -/
def Ramsey (F : Finset R[X]) : Prop :=
  ∀ (K : Type) [Fintype K], ∃ (A : Finset R) (D : Finset ℕ),
    ∀ c : R → K, ∃ a ∈ A, Petal F c a D (c a)

/-- There is either a solution or a fan with `s` distinct petal colors,
none of which is the center color. Indexing petals by colors suffices. -/
def Fans (F : Finset R[X]) (K : Type) (s : ℕ) : Prop :=
  ∃ (A : Finset R) (D : Finset ℕ), ∀ c : R → K, ∃ a ∈ A,
    Petal F c a D (c a) ∨
    ∃ T : Finset K, T.card = s ∧ c a ∉ T ∧ ∀ k ∈ T, Petal F c a D k

lemma shiftSub_identity (q p : R[X]) (a b : R) (d e : ℕ) :
    a + b - q.eval (d : R) + p.eval ((d + e : ℕ) : R) =
      a + p.eval (e : R) + (b + (shiftSub q p e).eval (d : R)) := by
  rw [eval_shiftSub]
  abel

/-- Bundle the old test vertices into a single finite palette. After applying
Ramsey for the reduced family, the old petals and the old center can all be
moved to petals at a common new center. -/
lemma fans_succ [Fintype K] (h0 : ∀ p ∈ F, p.eval 0 = 0)
    (hred : ∀ E : Finset ℕ, E.Nonempty → Ramsey (reduceFam F q E))
    {s : ℕ} (hs : Fans F K s) : Fans F K (s + 1) := by
  classical
  obtain ⟨A, D, hold⟩ := hs
  let E := insert 0 D
  let V := (A ×ˢ (F ×ˢ E)).image fun v ↦ v.1 + v.2.1.eval (v.2.2 : R)
  obtain ⟨B, L, hnew⟩ := hred E (Finset.insert_nonempty ..) (V → K)
  let AB := (A ×ˢ B).image fun ab ↦ ab.1 + ab.2
  let A' := AB ∪ (AB ×ˢ L).image fun u ↦ u.1 - q.eval (u.2 : R)
  let D' := D ∪ (L ×ˢ E).image fun de ↦ de.1 + de.2
  refine ⟨A', D', ?_⟩
  intro c
  obtain ⟨b, hb, d, hd, hdpos, hmatch⟩ := hnew fun y v ↦ c (v.val + y)
  obtain ⟨a, ha, h⟩ := hold fun x ↦ c (x + b)
  have hab : a + b ∈ AB :=
    Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩
  rcases h with ⟨e, he, hpos, hm⟩ | ⟨T, hcard, hnot, hpetals⟩
  · -- A full solution for the translated coloring.
    refine ⟨a + b, Finset.mem_union_left _ hab, Or.inl
      ⟨e, Finset.mem_union_left _ he, hpos, ?_⟩⟩
    intro p hp
    rw [add_right_comm]
    exact hm p hp
  · let z := a + b - q.eval (d : R)
    have hz : z ∈ A' := Finset.mem_union_right _ <| Finset.mem_image.mpr
      ⟨(a + b, d), Finset.mem_product.mpr ⟨hab, hd⟩, rfl⟩
    let T' := insert (c (a + b)) T
    have petals : ∀ k ∈ T', Petal F c z D' k := by
      intro k hk
      -- The former center is treated as an extra petal of step zero.
      have horig : ∃ e ∈ E, ∀ p ∈ F, c (a + p.eval (e : R) + b) = k := by
        rcases Finset.mem_insert.mp hk with rfl | hk
        · refine ⟨0, Finset.mem_insert_self .., ?_⟩
          intro p hp
          rw [Nat.cast_zero, h0 p hp, add_zero]
        · obtain ⟨e, he, -, hm⟩ := hpetals k hk
          exact ⟨e, Finset.mem_insert_of_mem he, hm⟩
      obtain ⟨e, he, hm⟩ := horig
      refine ⟨d + e, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(d, e), Finset.mem_product.mpr ⟨hd, he⟩, rfl⟩), Nat.lt_add_right e hdpos, ?_⟩
      intro p hp
      have hv : a + p.eval (e : R) ∈ V := Finset.mem_image.mpr
        ⟨(a, p, e), Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hp, he⟩⟩, rfl⟩
      have hg := hmatch (shiftSub q p e) (mem_reduceFam.mpr ⟨p, hp, e, he, rfl⟩)
      unfold z
      rw [shiftSub_identity]
      exact (congrFun hg ⟨_, hv⟩).trans (hm p hp)
    refine ⟨z, hz, ?_⟩
    by_cases h : c z ∈ T'
    · exact Or.inl (petals _ h)
    · exact Or.inr ⟨T', (Finset.card_insert_of_notMem hnot).trans
        (congrArg Nat.succ hcard), h, petals⟩

lemma ramsey_of_reductions (h0 : ∀ p ∈ F, p.eval 0 = 0)
    (hred : ∀ E : Finset ℕ, E.Nonempty → Ramsey (reduceFam F q E)) : Ramsey F := by
  intro K _
  have fans : ∀ s, Fans F K s := by
    intro s
    induction s with
    | zero =>
      exact ⟨{0}, ∅, fun c ↦ ⟨0, Finset.mem_singleton_self _,
        Or.inr ⟨∅, rfl, Finset.notMem_empty _, fun k hk ↦ (Finset.notMem_empty k hk).elim⟩⟩⟩
    | succ s ih => exact fans_succ h0 hred ih
  obtain ⟨A, D, h⟩ := fans (Fintype.card K)
  refine ⟨A, D, ?_⟩
  intro c
  obtain ⟨a, ha, ha'⟩ := h c
  refine ⟨a, ha, ?_⟩
  rcases ha' with hsol | ⟨T, hcard, hnot, -⟩
  · exact hsol
  · exact (hnot (T.eq_univ_of_card hcard ▸ Finset.mem_univ (c a))).elim

/-! ### PET induction -/

open Classical in
lemma ramsey_of_erase (h : Ramsey (F.erase 0)) : Ramsey F := by
  intro K _
  obtain ⟨A, D, h⟩ := h K
  refine ⟨A, D, ?_⟩
  intro c
  obtain ⟨a, ha, d, hd, hdpos, hm⟩ := h c
  refine ⟨a, ha, d, hd, hdpos, ?_⟩
  intro p hp
  by_cases h : p = 0
  · simp [h]
  · exact hm p (Finset.mem_erase.mpr ⟨h, hp⟩)

lemma ramsey_nonzero (F : Finset R[X]) (h0 : ∀ p ∈ F, p.eval 0 = 0)
    (hn : 0 ∉ F) : Ramsey F := by
  classical
  induction F using (InvImage.wf weight wellFounded_lt).induction with
  | h F ih =>
    by_cases hF : F.Nonempty
    · obtain ⟨q, hq, hmin⟩ := F.exists_min_image natDegree hF
      have hqpos : 0 < q.natDegree := by
        apply Nat.pos_of_ne_zero
        intro hd
        have he := eq_C_of_natDegree_eq_zero hd
        rw [coeff_zero_eq_eval_zero, h0 q hq, map_zero] at he
        exact hn (he ▸ hq)
      apply ramsey_of_reductions (q := q) h0
      intro E hE
      apply ramsey_of_erase
      refine ih _ (weight_lt hq hqpos hmin hE) ?_ (Finset.notMem_erase _ _)
      intro u hu
      obtain ⟨p, -, e, -, rfl⟩ := mem_reduceFam.mp (Finset.mem_of_mem_erase hu)
      simp only [shiftSub, eval_sub, taylor_eval, zero_add, eval_C, h0 q hq, sub_self]
    · intro K _
      exact ⟨{0}, {1}, fun _ ↦ ⟨0, Finset.mem_singleton_self _, 1,
        Finset.mem_singleton_self _, zero_lt_one, fun p hp ↦ (hF ⟨p, hp⟩).elim⟩⟩

/-- Finite polynomial Ramsey theorem over a commutative ring. -/
theorem ramsey (F : Finset R[X]) (h0 : ∀ p ∈ F, p.eval 0 = 0) : Ramsey F := by
  classical
  exact ramsey_of_erase (ramsey_nonzero _ (fun p hp ↦ h0 p (Finset.mem_of_mem_erase hp))
    (Finset.notMem_erase _ _))

/-- Package the candidate pairs as a nonempty finite type of witnesses.
Inserting `(0, 1)` guarantees nonemptiness even if the palette is empty. -/
theorem finite_patterns (K : Type) [Fintype K] (F : Finset R[X])
    (h0 : ∀ p ∈ F, p.eval 0 = 0) :
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (t : E → ℕ) (a : E → R),
      (∀ e, 0 < t e) ∧ ∀ c : R → K, ∃ e, ∀ p ∈ F,
        c (a e) = c (a e + p.eval (t e : R)) := by
  classical
  obtain ⟨A, D, h⟩ := ramsey F h0 K
  let W := (insert (0, 1) (A ×ˢ D)).filter fun w ↦ 0 < w.2
  have hW : W.Nonempty := ⟨(0, 1), Finset.mem_filter.mpr
    ⟨Finset.mem_insert_self .., zero_lt_one⟩⟩
  refine ⟨↥W, inferInstance, hW.to_subtype, fun w ↦ w.val.2, fun w ↦ w.val.1,
    fun w ↦ (Finset.mem_filter.mp w.property).2, ?_⟩
  intro c
  obtain ⟨a, ha, d, hd, hdpos, hm⟩ := h c
  have hw : (a, d) ∈ W := Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Finset.mem_product.mpr ⟨ha, hd⟩), hdpos⟩
  exact ⟨⟨(a, d), hw⟩, fun p hp ↦ (hm p hp).symm⟩

/-! ### Tuples of integer polynomials -/

lemma eval_tuple {ι : Type} [Fintype ι] (p : ι → ℤ[X]) (z : ι → ℤ) (x : ι) :
    ((piEquiv (fun _ : ι ↦ ℤ)).symm p).eval z x = (p x).eval (z x) := by
  let f := Pi.evalRingHom (fun _ : ι ↦ ℤ) x
  have h : ((piEquiv (fun _ : ι ↦ ℤ)).symm p).map f = p x :=
    congrFun ((piEquiv (fun _ : ι ↦ ℤ)).apply_symm_apply p) x
  exact (eval_map_apply (p := (piEquiv (fun _ : ι ↦ ℤ)).symm p) f z).symm.trans
    (by rw [h]; rfl)

/-- Finite polynomial van der Waerden for tuples of polynomials vanishing at zero. -/
theorem tupleVDW (ι K : Type) [Fintype ι] [Fintype K] (S : Finset (ι → ℤ[X]))
    (h0 : ∀ p ∈ S, ∀ x, (p x).eval 0 = 0) :
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (t : E → ℕ) (a : E → ι → ℤ),
      (∀ e, 0 < t e) ∧ ∀ c : (ι → ℤ) → K, ∃ e, ∀ p ∈ S,
        c (a e) = c (fun x ↦ a e x + (p x).eval (t e : ℤ)) := by
  classical
  let pack := (piEquiv (fun _ : ι ↦ ℤ)).symm
  have hpack : ∀ u ∈ S.image pack, u.eval 0 = 0 := by
    intro u hu
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hu
    funext x
    exact (eval_tuple p 0 x).trans (h0 p hp x)
  obtain ⟨E, hE, hne, t, a, ht, hm⟩ := finite_patterns K _ hpack
  refine ⟨E, hE, hne, t, a, ht, ?_⟩
  intro c
  obtain ⟨e, he⟩ := hm c
  refine ⟨e, ?_⟩
  intro p hp
  refine (he _ (Finset.mem_image_of_mem pack hp)).trans (congrArg c ?_)
  funext x
  exact congrArg (a e x + ·) (eval_tuple p (t e : ι → ℤ) x)

end
end PolyRamsey

/-- The monomial case of polynomial van der Waerden, with the same finite
list of translations and positive steps working for every coloring. -/
theorem polyVDW (X K : Type) [Fintype X] [Fintype K] (w : X → ℕ) (S : Finset (X → ℤ)) :
    ∃ (E : Type) (_ : Fintype E) (_ : Nonempty E) (t : E → ℕ) (a : E → X → ℤ),
      (∀ e, 0 < t e) ∧ ∀ c : (X → ℤ) → K, ∃ e, ∀ v ∈ S,
        c (a e) = c (fun x ↦ a e x + v x * (t e : ℤ) ^ (w x + 1)) := by
  classical
  let P : (X → ℤ) → X → Polynomial ℤ := fun v x ↦
    Polynomial.C (v x) * Polynomial.X ^ (w x + 1)
  have h0 : ∀ p ∈ S.image P, ∀ x, (p x).eval 0 = 0 := by
    intro p hp x
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hp
    simp [P]
  obtain ⟨E, hE, hne, t, a, ht, hm⟩ := PolyRamsey.tupleVDW X K _ h0
  refine ⟨E, hE, hne, t, a, ht, ?_⟩
  intro c
  obtain ⟨e, he⟩ := hm c
  refine ⟨e, ?_⟩
  intro v hv
  simpa [P] using he _ (Finset.mem_image_of_mem P hv)

end Erdos172
