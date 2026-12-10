import Submission.OrderDesign

/-!
# Screening ordered quadrangles

With two point labels fixed, we encode the remaining branches by two vertices
or four pencil labels. This applies before screening: only `Base` and linearity
are needed. We then charge each failed readiness condition to its pair of roles
and ordered pair of labels.
-/

namespace Cap713.OrderDesign

open Finset Function SimpleGraph
open OrderFrame (label eq_of_label_eq)
noncomputable section

variable {n w : ℕ} {X : SimpleGraph (Fin n)} {q : Quad n}

/-- The first four point roles are the branches. -/
def branchRole (a : Fin 4) : Fin 7 := a.castAdd 3

/-- The last three point roles are the opposite-side meets. -/
def diagRole (d : Fin 3) : Fin 7 := d.natAdd 4

@[simp] theorem point_branchRole (X : SimpleGraph (Fin n)) (q : Quad n) (a : Fin 4) :
    point X q (branchRole a) = q a := by fin_cases a <;> rfl

@[simp] theorem point_diagRole (X : SimpleGraph (Fin n)) (q : Quad n) (d : Fin 3) :
    point X q (diagRole d) = diagonal X q d := by fin_cases d <;> rfl

private theorem role_cases : ∀ i : Fin 7,
    (∃ a, i = branchRole a) ∨ (∃ d, i = diagRole d) := by decide

/- Finite incidence facts about the fixed quadrangle, independent of `X`. -/

private abbrev EndOn (a : Fin 4) (s : Fin 6) : Prop := a = (ends s).1 ∨ a = (ends s).2
private abbrev AtDiag (d : Fin 3) (s : Fin 6) : Prop :=
  s = (opposite d).1 ∨ s = (opposite d).2

private theorem Base.at_end (h : Base X q) {a s} (ha : EndOn a s) : X.Adj (q a) (side X q s) := by
  rcases ha with rfl | rfl
  · exact (h.sideAdj s).1
  · exact (h.sideAdj s).2

private theorem Base.at_diag (h : Base X q) {d s} (hd : AtDiag d s) :
    X.Adj (diagonal X q d) (side X q s) := by
  rcases hd with rfl | rfl
  · exact (h.diagAdj d).1
  · exact (h.diagAdj d).2

/-- A side `t` of the diagonal opposite the branch, and a side `s` joining
that branch to an endpoint `b` of `t`. -/
private theorem separating_sides : ∀ (a : Fin 4) (d : Fin 3),
    ∃ (t s : Fin 6) (b : Fin 4), AtDiag d t ∧ EndOn b t ∧ EndOn a s ∧ EndOn b s ∧
      a ≠ b ∧ t ≠ s := by decide

/-- At each branch there is a side from each of two distinct pencils, and
these sides are different. -/
private theorem corner_sides : ∀ (a : Fin 4) (d e : Fin 3), d ≠ e →
    ∃ s t : Fin 6, AtDiag d s ∧ AtDiag e t ∧ EndOn a s ∧ EndOn a t ∧ s ≠ t := by decide

/-- A diagonal cannot equal a branch: that would place the branch on the
opposite side `t`, giving `t` and `s` two common branches. -/
theorem Base.branch_ne_diagonal (h : Base X q) (hl : OrderFrame.Linear X) (a : Fin 4) (d : Fin 3) :
    q a ≠ diagonal X q d := by
  obtain ⟨t, s, b, hdt, hbt, has, hbs, hab, hts⟩ := separating_sides a d
  intro he
  exact h.sides.ne hts (hl (he ▸ h.at_diag hdt) (h.at_end has) (h.at_end hbt) (h.at_end hbs)
    (h.branches.ne hab))

private theorem Base.diagonal_injective (h : Base X q) (hl : OrderFrame.Linear X) :
    Injective (diagonal X q) := by
  intro d e hde
  by_contra hne
  obtain ⟨s, t, hds, het, has, hat, hst⟩ := corner_sides 0 d e hne
  exact h.branch_ne_diagonal hl 0 d (hl.meet (h.at_end has) (h.at_end hat)
    (h.at_diag hds) (hde ▸ h.at_diag het) (h.sides.ne hst))

/-- All seven point roles of a base already have distinct labels. -/
theorem Base.point_inj (h : Base X q) (hl : OrderFrame.Linear X) : Injective (point X q) := by
  intro i j he
  rcases role_cases i with ⟨a, rfl⟩ | ⟨d, rfl⟩ <;> rcases role_cases j with ⟨b, rfl⟩ | ⟨e, rfl⟩ <;>
    simp only [point_branchRole, point_diagRole] at he
  · exact congrArg branchRole (h.branches he)
  · exact (h.branch_ne_diagonal hl a e he).elim
  · exact (h.branch_ne_diagonal hl b d he.symm).elim
  · exact congrArg diagRole (h.diagonal_injective hl he)

/-- The base tuples with two prescribed point labels at the indicated roles. -/
def pointFiber (X : SimpleGraph (Fin n)) (i j : Fin 7) (x y : Fin n) : Finset (Quad n) :=
  (bases X).filter fun q ↦ point X q i = x ∧ point X q j = y

@[simp] theorem mem_pointFiber {i j : Fin 7} {x y : Fin n} :
    q ∈ pointFiber X i j x y ↔ Base X q ∧ point X q i = x ∧ point X q j = y := by
  simp [pointFiber, bases]

/-- It suffices to supply a code on bases. Equal codes need only determine
`q` when the two prescribed point labels agree. -/
private theorem card_pointFiber_of_code {C : Type*} [Fintype C] {i j : Fin 7} {x y : Fin n}
    (code : ∀ (q : Quad n), Base X q → C)
    (det : ∀ {q r} (h : Base X q) (h' : Base X r), point X q i = point X r i →
      point X q j = point X r j → code q h = code r h' → q = r) :
    #(pointFiber X i j x y) ≤ Fintype.card C := by
  let enc (q : pointFiber X i j x y) := code q (mem_pointFiber.mp q.property).1
  suffices Injective enc by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective enc this
  intro q r hk
  obtain ⟨hq, hqi, hqj⟩ := mem_pointFiber.mp q.property
  obtain ⟨hr, hri, hrj⟩ := mem_pointFiber.mp r.property
  exact Subtype.ext (det hq hr (hqi.trans hri.symm) (hqj.trans hrj.symm) hk)

private theorem two_remaining : ∀ a b : Fin 4, a ≠ b →
    ∃ c f : Fin 4, ∀ k : Fin 4, k = a ∨ k = b ∨ k = c ∨ k = f := by decide

/-- Two fixed branch labels leave only the other two coordinates free. -/
theorem card_pointFiber_branches (X : SimpleGraph (Fin n)) {a b : Fin 4} (hab : a ≠ b)
    (x y : Fin n) : #(pointFiber X (branchRole a) (branchRole b) x y) ≤ n ^ 2 := by
  obtain ⟨c, f, hcover⟩ := two_remaining a b hab
  calc
    _ ≤ Fintype.card (Fin n × Fin n) := by
      apply card_pointFiber_of_code (fun q _ ↦ (q c, q f))
      intro q r _ _ ha hb hk
      simp only [point_branchRole] at ha hb
      obtain ⟨hc, hf⟩ := Prod.mk.inj hk
      funext k
      rcases hcover k with rfl | rfl | rfl | rfl <;> assumption
    _ = _ := by simp [sq]

/-- For a given branch `a` and diagonal `d`, name their common side `s`,
its other endpoint `b`, and the side `t` opposite it. -/
private theorem branch_layout : ∀ (a : Fin 4) (d : Fin 3),
    ∃ (s t : Fin 6) (b : Fin 4), AtDiag d s ∧ AtDiag d t ∧ EndOn a s ∧ EndOn b s ∧
      ∀ k : Fin 4, k = a ∨ k = b ∨ k = (ends t).1 ∨ k = (ends t).2 := by decide

open scoped Classical in
/-- The common side is forced by linearity. Encode its other endpoint, the
opposite side at the diagonal, and the two ordered endpoints of that side. -/
theorem card_pointFiber_branch_diag (X : SimpleGraph (Fin n)) (hl : OrderFrame.Linear X)
    (hd : ∀ v, X.degree v ≤ w) (a : Fin 4) (d : Fin 3) (x y : Fin n) :
    #(pointFiber X (branchRole a) (diagRole d) x y) ≤ w ^ 4 := by
  obtain ⟨s, t, b, hds, hdt, has, hbs, hcover⟩ := branch_layout a d
  let code (q : Quad n) (h : Base X q) : Fin w × Fin w × Fin w × Fin w :=
    (label hd (h.at_end hbs).symm, label hd (h.at_diag hdt),
     label hd (h.sideAdj t).1.symm, label hd (h.sideAdj t).2.symm)
  calc
    _ ≤ Fintype.card (Fin w × Fin w × Fin w × Fin w) := by
      apply card_pointFiber_of_code code
      intro q r h h' ha he hk
      simp only [point_branchRole] at ha
      simp only [point_diagRole] at he
      simp only [code, Prod.mk.injEq] at hk
      have hs : side X q s = side X r s := hl (h.at_end has) (ha ▸ h'.at_end has)
        (h.at_diag hds) (he ▸ h'.at_diag hds) (h.branch_ne_diagonal hl a d)
      have hb := eq_of_label_eq hd hs hk.1
      have ht := eq_of_label_eq hd he hk.2.1
      have hc := eq_of_label_eq hd ht hk.2.2.1
      have hf := eq_of_label_eq hd ht hk.2.2.2
      funext k
      rcases hcover k with rfl | rfl | rfl | rfl <;> assumption
    _ = _ := by simp [pow_succ, mul_assoc]

open scoped Classical in
private def pencilPair (hd : ∀ v, X.degree v ≤ w) (d : Fin 3) (h : Base X q) : Fin w × Fin w :=
  (label hd (h.diagAdj d).1, label hd (h.diagAdj d).2)

open scoped Classical in
private theorem side_eq_of_pencilPair {r : Quad n} (hd : ∀ v, X.degree v ≤ w) {d : Fin 3}
    (h : Base X q) (h' : Base X r) (he : diagonal X q d = diagonal X r d)
    (hk : pencilPair hd d h = pencilPair hd d h') {s : Fin 6} (hs : AtDiag d s) :
    side X q s = side X r s := by
  rcases hs with rfl | rfl
  · exact eq_of_label_eq hd he (congrArg Prod.fst hk)
  · exact eq_of_label_eq hd he (congrArg Prod.snd hk)

open scoped Classical in
/-- Fixing two diagonal labels, encode their four incident sides in their
respective pencils. Each branch is the unique meet of two of the encoded sides. -/
theorem card_pointFiber_diags (X : SimpleGraph (Fin n)) (hl : OrderFrame.Linear X)
    (hd : ∀ v, X.degree v ≤ w) {d e : Fin 3} (hne : d ≠ e) (x y : Fin n) :
    #(pointFiber X (diagRole d) (diagRole e) x y) ≤ w ^ 4 := by
  calc
    _ ≤ Fintype.card ((Fin w × Fin w) × (Fin w × Fin w)) := by
      apply card_pointFiber_of_code (fun _ h ↦ (pencilPair hd d h, pencilPair hd e h))
      intro q r h h' hdia he hk
      simp only [point_diagRole] at hdia he
      funext a
      obtain ⟨s, t, hds, het, has, hat, hst⟩ := corner_sides a d e hne
      have hs := side_eq_of_pencilPair hd h h' hdia (congrArg Prod.fst hk) hds
      have ht := side_eq_of_pencilPair hd h h' he (congrArg Prod.snd hk) het
      exact hl.meet (h.at_end has) (h.at_end hat) (hs ▸ h'.at_end has) (ht ▸ h'.at_end hat)
        (h.sides.ne hst)
    _ = _ := by simp [pow_succ, mul_assoc]

/-- Swapping the roles and their prescribed labels leaves the fiber unchanged. -/
theorem pointFiber_swap (i j : Fin 7) (x y : Fin n) :
    pointFiber X i j x y = pointFiber X j i y x := by
  ext q
  simp only [mem_pointFiber]
  exact and_congr_right' and_comm

open scoped Classical in
/-- Uniform fixed-label bound for any two *distinct roles*. -/
theorem card_pointFiber_le (X : SimpleGraph (Fin n)) (hl : OrderFrame.Linear X)
    (hd : ∀ v, X.degree v ≤ w) {i j : Fin 7} (hne : i ≠ j) (x y : Fin n) :
    #(pointFiber X i j x y) ≤ n ^ 2 + w ^ 4 := by
  rcases role_cases i with ⟨a, rfl⟩ | ⟨d, rfl⟩ <;> rcases role_cases j with ⟨b, rfl⟩ | ⟨e, rfl⟩
  · exact (card_pointFiber_branches X (fun h ↦ hne (congrArg branchRole h)) x y).trans
      (Nat.le_add_right ..)
  · exact (card_pointFiber_branch_diag X hl hd a e x y).trans (Nat.le_add_left ..)
  · rw [pointFiber_swap]
    exact (card_pointFiber_branch_diag X hl hd b d y x).trans (Nat.le_add_left ..)
  · exact (card_pointFiber_diags X hl hd (fun h ↦ hne (congrArg diagRole h)) x y).trans
      (Nat.le_add_left ..)

/- Count failures by an ordered pair of distinct roles and an ordered pair of
labels. An overlapping cover is enough. -/

variable (X : SimpleGraph (Fin n))

private def screenLoss {m : ℕ} (role : Fin m → Fin 7) (labels : Finset (Fin n × Fin n)) :
    Finset (Quad n) :=
  (univ : Finset (Fin m)).offDiag.biUnion fun ij ↦
    labels.biUnion fun xy ↦ pointFiber X (role ij.1) (role ij.2) xy.1 xy.2

private theorem mem_screenLoss {m : ℕ} {role : Fin m → Fin 7} {labels : Finset (Fin n × Fin n)}
    {a b : Fin m} (hne : a ≠ b) (h : Base X q)
    (hp : (point X q (role a), point X q (role b)) ∈ labels) : q ∈ screenLoss X role labels :=
  mem_biUnion.mpr ⟨(a,b), mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hne⟩,
    mem_biUnion.mpr ⟨_, hp, mem_pointFiber.mpr ⟨h, rfl, rfl⟩⟩⟩

private theorem card_screenLoss {m : ℕ} (role : Fin m → Fin 7) (labels : Finset (Fin n × Fin n))
    (B : ℕ) (h : ∀ a b, a ≠ b → ∀ x y, #(pointFiber X (role a) (role b) x y) ≤ B) :
    #(screenLoss X role labels) ≤ (m * m - m) * (#labels * B) := by
  unfold screenLoss
  calc
    _ ≤ #(univ : Finset (Fin m)).offDiag * (#labels * B) := by
      apply card_biUnion_le_card_mul
      intro ij hij
      exact card_biUnion_le_card_mul labels _ B fun xy _ ↦ h _ _ (mem_offDiag.mp hij).2.2 xy.1 xy.2
    _ = _ := by rw [offDiag_card, card_univ, Fintype.card_fin]

open scoped Classical in
private def adjPairs : Finset (Fin n × Fin n) :=
  univ.biUnion fun x ↦ (X.neighborFinset x).image fun y ↦ (x, y)

open scoped Classical in
private theorem mem_adjPairs {x y : Fin n} (h : X.Adj x y) : (x,y) ∈ adjPairs X :=
  mem_biUnion.mpr ⟨x, mem_univ _, mem_image.mpr ⟨y, (X.mem_neighborFinset x y).mpr h, rfl⟩⟩

open scoped Classical in
private theorem card_adjPairs_le (hd : ∀ v, X.degree v ≤ w) : #(adjPairs X) ≤ n * w := by
  unfold adjPairs
  calc
    _ ≤ #(univ : Finset (Fin n)) * w := by
      apply card_biUnion_le_card_mul
      intro x _
      exact card_image_le.trans (by simpa only [card_neighborFinset_eq_degree] using hd x)
    _ = _ := by simp

private theorem screen_cover : bases X ⊆ readies X ∪ screenLoss X diagRole (missing X) ∪
    screenLoss X id (adjPairs X) := by
  classical
  intro q hq
  have hb : Base X q := (mem_filter.mp hq).2
  by_contra hn
  simp only [mem_union, not_or] at hn
  apply hn.1.1
  refine mem_filter.mpr ⟨mem_univ _, hb, ?_, ?_⟩
  · intro d e hde
    by_contra hbad
    apply hn.1.2 (mem_screenLoss X hde hb ?_)
    simpa [missing] using hbad
  · intro a b hab
    have hne : a ≠ b := fun he ↦ hab.ne (congrArg (point X q) he)
    exact hn.2 (mem_screenLoss X (role := id) hne hb (mem_adjPairs X hab))

open scoped Classical in
/-- The six ordered distinct diagonal pairs can fail to join; among the seven
points, only the 42 pairs of distinct roles can be adjacent. -/
theorem card_readies_bound_sharp (hl : OrderFrame.Linear X) (hd : ∀ v, X.degree v ≤ w) :
    (bases X).card ≤ (readies X).card + 6 * ((missing X).card * w ^ 4) +
      42 * ((n * w) * (n ^ 2 + w ^ 4)) := by
  have hm : #(screenLoss X diagRole (missing X)) ≤ 6 * (#(missing X) * w ^ 4) :=
    card_screenLoss X diagRole (missing X) _ fun _ _ hne ↦ card_pointFiber_diags X hl hd hne
  have ha : #(screenLoss X id (adjPairs X)) ≤ 42 * ((n * w) * (n ^ 2 + w ^ 4)) := calc
    _ ≤ (7 * 7 - 7) * (#(adjPairs X) * (n ^ 2 + w ^ 4)) :=
      card_screenLoss X id (adjPairs X) _ fun _ _ hne ↦ card_pointFiber_le X hl hd hne
    _ ≤ _ := Nat.mul_le_mul_left 42 (Nat.mul_le_mul_right _ (card_adjPairs_le X hd))
  have hc := card_le_card (screen_cover X)
  have h₁ := card_union_le (readies X) (screenLoss X diagRole (missing X))
  have h₂ := card_union_le (readies X ∪ screenLoss X diagRole (missing X)) (screenLoss X id (adjPairs X))
  omega

open scoped Classical in
/-- Single-constant cleanup bound, with no positivity or regularity assumption. -/
theorem card_readies_bound (hl : OrderFrame.Linear X) (hd : ∀ v, X.degree v ≤ w) :
    (bases X).card ≤ (readies X).card +
      100 * (((missing X).card + n * w) * (n ^ 2 + w ^ 4)) := by
  have h := card_readies_bound_sharp X hl hd
  simp only [add_mul, mul_add] at h ⊢
  omega

/-- Variant using a supplied adjacency decision procedure for the degrees. -/
theorem card_readies_bound_of_degree_le [DecidableRel X.Adj] (hl : OrderFrame.Linear X)
    (hd : ∀ v, X.degree v ≤ w) :
    (bases X).card ≤ (readies X).card +
      100 * (((missing X).card + n * w) * (n ^ 2 + w ^ 4)) := by
  apply card_readies_bound X hl
  convert! hd

end
end Cap713.OrderDesign
