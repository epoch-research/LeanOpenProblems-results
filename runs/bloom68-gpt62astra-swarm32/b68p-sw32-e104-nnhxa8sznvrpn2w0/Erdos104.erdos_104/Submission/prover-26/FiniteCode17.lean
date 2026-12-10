import Submission.RankBits17

/-!
# Encoding a finite rank square at a torus root

`FiniteArray.code` is exactly a `periodic` sample in the fixed `RankBits17` dictionary.
Equality of labels is tested on the quotient; successors, in contrast, use the signed
*difference of ordinary square representatives*. Thus a successor stays on one translated
copy of the square. `next_place_iff` and `next_into_place_iff` recover its two endpoints,
even when several slots have the same label, or a permutation cycle has length one.
-/

namespace Erdos104.Stationary

abbrev Torus (m : ℕ) := ZMod m × ZMod m

namespace Torus

def reduce (m : ℕ) : Grid →+ Torus m where
  toFun u := (u.1, u.2)
  map_zero' := by simp
  map_add' u v := by ext <;> simp

/-- The ordinary nonnegative representatives; not a homomorphism. -/
def rep {m : ℕ} (t : Torus m) : Grid := (t.1.val, t.2.val)

@[simp] theorem reduce_rep {m : ℕ} [NeZero m] (t : Torus m) : reduce m (rep t) = t := by
  ext <;> simp [reduce, rep]

theorem rep_bounds {m : ℕ} [NeZero m] (t : Torus m) :
    0 ≤ (rep t).1 ∧ (rep t).1 < m ∧ 0 ≤ (rep t).2 ∧ (rep t).2 < m := by
  change (0 : ℤ) ≤ (t.1.val : ℤ) ∧ (t.1.val : ℤ) < m ∧ 0 ≤ (t.2.val : ℤ) ∧ (t.2.val : ℤ) < m
  exact_mod_cast And.intro (Nat.zero_le _) (And.intro t.1.val_lt (And.intro (Nat.zero_le _) t.2.val_lt))

def site {m : ℕ} (r : Torus m) (u : Grid) : Torus m := r + reduce m u

@[simp] theorem site_zero {m : ℕ} (r : Torus m) : site r 0 = r := by simp [site]

@[simp] theorem site_add_reduce_sub {m : ℕ} (r : Torus m) (u v : Grid) :
    site r u + reduce m (v - u) = site r v := by simp only [site, map_sub]; abel

/-- Sheet offset. In the code rooted at `r`, the translates of the square have
translation vectors reducing to `-r`. -/
def sheet {m : ℕ} (r : Torus m) (u : Grid) : Grid := u - rep (site r u)

@[simp] theorem reduce_sheet {m : ℕ} [NeZero m] (r : Torus m) (u : Grid) :
    reduce m (sheet r u) = -r := by simp [sheet, site]

@[simp] theorem sheet_add_rep {m : ℕ} (r : Torus m) (u : Grid) :
    sheet r u + rep (site r u) = u := sub_add_cancel ..

theorem site_add_rep {m : ℕ} [NeZero m] {r : Torus m} {z : Grid}
    (hz : reduce m z = -r) (t : Torus m) : site r (z + rep t) = t := by simp [site,hz]

@[simp] theorem card {m : ℕ} [NeZero m] : Fintype.card (Torus m) = m^2 := by
  simp [Torus, sq]

end Torus

/-- Finite data before any asymptotic bounds. Each occupied root has exactly three
ordered slots. `label` gives the actual point, so equals means equality of true labels.
No coordinates or permutation on unoccupied sites have to be invented. -/
structure FiniteArray (m : ℕ) [NeZero m] where
  occupied : Finset (Torus m)
  center : ↥occupied → ℝ × ℝ
  label : (↥occupied × Role) → ℝ × ℝ
  perm : Equiv.Perm (↥occupied × Role)
  label_perm : ∀ a, label (perm a) = label a

theorem same_add_iff_bit (x : Code) (u : Grid) (i : Role) (d : Grid) (j : Role) :
    Same x (u,i) (u+d,j) ↔ x u (.same i d j) = true := by simp [Same]

theorem next_add_iff_bit (x : Code) (u : Grid) (i : Role) (d : Grid) (j : Role) :
    Next x (u,i) (u+d,j) ↔ x u (.next i d j) = true := by simp [Next]

namespace FiniteArray

open Torus
variable {m : ℕ} [NeZero m] (A : FiniteArray m)

abbrev FSlot := ↥A.occupied × Role

def jump (a : A.FSlot) : Grid := rep (A.perm a).1.val - rep a.1.val

@[simp] theorem reduce_jump (a : A.FSlot) : reduce m (A.jump a) = (A.perm a).1.val - a.1.val := by
  simp [jump]

theorem land_jump (a : A.FSlot) : a.1.val + reduce m (A.jump a) = (A.perm a).1.val := by simp

noncomputable def bits (t : Torus m) : Key → Bool := by
  classical
  exact fun
    | .mark => decide (t ∈ A.occupied)
    | .same i d j => decide (∃ h : t ∈ A.occupied, ∃ h' : t + reduce m d ∈ A.occupied,
        A.label (⟨t,h⟩, i) = A.label (⟨_,h'⟩, j))
    | .next i d j => decide (∃ h : t ∈ A.occupied,
        (A.perm (⟨t,h⟩, i)).2 = j ∧ d = A.jump (⟨t,h⟩, i))

noncomputable def code (r : Torus m) : Code := periodic (reduce m) A.bits r

theorem shift_code (r : Torus m) (u : Grid) : shift u (A.code r) = A.code (site r u) :=
  periodic_shift ..

@[simp] theorem marked_iff (r : Torus m) (u : Grid) :
    Marked (A.code r) u ↔ site r u ∈ A.occupied := by classical simp [Marked, code, periodic, bits, site]

@[simp] theorem active_iff (r : Torus m) (a : Slot) :
    Active (A.code r) a ↔ site r a.1 ∈ A.occupied := A.marked_iff ..

/-- Finite slot seen in the quotient from an active slot of the rooted plane. -/
def project (r : Torus m) (a : Slot) (h : site r a.1 ∈ A.occupied) : A.FSlot := (⟨_,h⟩,a.2)

theorem same_iff (r : Torus m) (a b : Slot) : Same (A.code r) a b ↔
    ∃ ha : site r a.1 ∈ A.occupied, ∃ hb : site r b.1 ∈ A.occupied,
      A.label (A.project r a ha) = A.label (A.project r b hb) := by
  classical
  change decide (∃ h : site r a.1 ∈ A.occupied, ∃ h' : site r a.1 + reduce m (b.1-a.1) ∈ A.occupied,
      A.label (⟨_,h⟩,a.2) = A.label (⟨_,h'⟩,b.2)) = true ↔ _
  simp only [decide_eq_true_eq, site_add_reduce_sub, project]

theorem same_endpoints {r : Torus m} {a b : Slot} (h : Same (A.code r) a b) :
    Active (A.code r) a ∧ Active (A.code r) b := by
  obtain ⟨ha,hb,_⟩ := (A.same_iff ..).1 h
  exact ⟨(A.active_iff ..).2 ha, (A.active_iff ..).2 hb⟩

theorem same_refl_iff (r : Torus m) (a : Slot) : Same (A.code r) a a ↔ Active (A.code r) a := by
  constructor
  · exact fun h => (A.same_endpoints h).1
  · intro h
    have ha := (A.active_iff ..).1 h
    exact (A.same_iff ..).2 ⟨ha,ha,rfl⟩

theorem same_symm {r : Torus m} {a b : Slot} (h : Same (A.code r) a b) : Same (A.code r) b a := by
  obtain ⟨ha,hb,he⟩ := (A.same_iff ..).1 h
  exact (A.same_iff ..).2 ⟨hb,ha,he.symm⟩

theorem same_trans {r : Torus m} {a b c : Slot} (h : Same (A.code r) a b) (h' : Same (A.code r) b c) :
    Same (A.code r) a c := by
  obtain ⟨ha,_,he⟩ := (A.same_iff ..).1 h
  obtain ⟨_,hc,he'⟩ := (A.same_iff ..).1 h'
  exact (A.same_iff ..).2 ⟨ha,hc,he.trans he'⟩

theorem next_iff (r : Torus m) (a b : Slot) : Next (A.code r) a b ↔
    ∃ ha : site r a.1 ∈ A.occupied, (A.perm (A.project r a ha)).2 = b.2 ∧
      b.1 - a.1 = A.jump (A.project r a ha) := by
  classical
  apply decide_eq_true_iff

/-- Place a finite slot on the translated copy of the square with offset `z`. -/
def place (z : Grid) (s : A.FSlot) : Slot := (z + rep s.1.val, s.2)

theorem site_place {r : Torus m} {z : Grid} (hz : reduce m z = -r) (s : A.FSlot) :
    site r (A.place z s).1 = s.1.val := site_add_rep hz _

theorem active_place {r : Torus m} {z : Grid} (hz : reduce m z = -r) (s : A.FSlot) :
    Active (A.code r) (A.place z s) := (A.active_iff ..).2 (by rw [A.site_place hz]; exact s.1.property)

@[simp] theorem project_place {r : Torus m} {z : Grid} (hz : reduce m z = -r) (s : A.FSlot)
    (h : site r (A.place z s).1 ∈ A.occupied) : A.project r (A.place z s) h = s :=
  Prod.ext (Subtype.ext (A.site_place hz s)) rfl

@[simp] theorem place_project (r : Torus m) (a : Slot) (h : site r a.1 ∈ A.occupied) :
    A.place (sheet r a.1) (A.project r a h) = a := Prod.ext (sheet_add_rep ..) rfl

theorem exists_place (r : Torus m) {a : Slot} (ha : Active (A.code r) a) :
    ∃ z, reduce m z = -r ∧ ∃ s : A.FSlot, a = A.place z s :=
  ⟨_, reduce_sheet r a.1, _, (A.place_project r a ((A.active_iff ..).1 ha)).symm⟩

theorem place_eq_iff {r : Torus m} {z w : Grid} (hz : reduce m z = -r) (hw : reduce m w = -r)
    {s t : A.FSlot} : A.place z s = A.place w t ↔ z = w ∧ s = t := by
  constructor
  · intro h
    have hsite := congrArg (fun a : Slot => site r a.1) h
    simp only [A.site_place hz, A.site_place hw] at hsite
    have hs : s = t := Prod.ext (Subtype.ext hsite) (congrArg (fun b : Slot => b.2) h)
    subst t
    exact ⟨add_right_cancel (congrArg Prod.fst h : z + rep s.1.val = w + rep s.1.val),rfl⟩
  · rintro ⟨rfl,rfl⟩; rfl

theorem same_place_iff {r : Torus m} {z w : Grid} (hz : reduce m z = -r) (hw : reduce m w = -r)
    (s t : A.FSlot) : Same (A.code r) (A.place z s) (A.place w t) ↔ A.label s = A.label t := by
  rw [A.same_iff]
  constructor
  · rintro ⟨h,h',he⟩; simpa only [A.project_place hz,A.project_place hw] using he
  · intro he
    exact ⟨(A.active_iff ..).1 (A.active_place hz s), (A.active_iff ..).1 (A.active_place hw t), by
      simpa only [A.project_place hz,A.project_place hw] using he⟩

/-- No alternate representative, and no congruent-but-different displacement, can be used. -/
theorem next_place_iff {r : Torus m} {z : Grid} (hz : reduce m z = -r) (s : A.FSlot) (b : Slot) :
    Next (A.code r) (A.place z s) b ↔ b = A.place z (A.perm s) := by
  rw [A.next_iff]
  constructor
  · rintro ⟨_,hj,hd⟩
    rw [A.project_place hz] at hj hd
    apply Prod.ext _ hj.symm
    rw [sub_eq_iff_eq_add] at hd
    rw [hd]
    dsimp [jump, place]
    abel
  · rintro rfl
    refine ⟨(A.active_iff ..).1 (A.active_place hz s),?_,?_⟩
    · rw [A.project_place hz]; rfl
    · rw [A.project_place hz]; simp [place, jump]

theorem next_cases {r : Torus m} {a b : Slot} (h : Next (A.code r) a b) :
    ∃ z, reduce m z = -r ∧ ∃ s : A.FSlot, a = A.place z s ∧ b = A.place z (A.perm s) := by
  obtain ⟨ha,_⟩ := (A.next_iff ..).1 h
  obtain ⟨z,hz,s,rfl⟩ := A.exists_place r ((A.active_iff ..).2 ha)
  exact ⟨z,hz,s,rfl,(A.next_place_iff hz s b).1 h⟩

theorem next_into_place_iff {r : Torus m} {z : Grid} (hz : reduce m z = -r) (a : Slot) (s : A.FSlot) :
    Next (A.code r) a (A.place z s) ↔ a = A.place z (A.perm.symm s) := by
  constructor
  · intro h
    obtain ⟨w,hw,t,rfl,he⟩ := A.next_cases h
    obtain ⟨rfl,hs⟩ := (A.place_eq_iff hz hw).1 he
    simp [hs]
  · rintro rfl
    rw [A.next_place_iff hz]; simp

theorem next_endpoints {r : Torus m} {a b : Slot} (h : Next (A.code r) a b) :
    Active (A.code r) a ∧ Active (A.code r) b ∧ Same (A.code r) a b := by
  obtain ⟨z,hz,s,rfl,rfl⟩ := A.next_cases h
  exact ⟨A.active_place hz s, A.active_place hz _, (A.same_place_iff hz hz ..).2 (A.label_perm s).symm⟩

theorem existsUnique_succ {r : Torus m} {a : Slot} (h : Active (A.code r) a) :
    ∃! b, Next (A.code r) a b := by
  obtain ⟨z,hz,s,rfl⟩ := A.exists_place r h
  exact ⟨_,(A.next_place_iff hz s _).2 rfl, fun b => (A.next_place_iff hz s b).1⟩

theorem existsUnique_pred {r : Torus m} {b : Slot} (h : Active (A.code r) b) :
    ∃! a, Next (A.code r) a b := by
  obtain ⟨z,hz,s,rfl⟩ := A.exists_place r h
  exact ⟨_,(A.next_into_place_iff hz _ s).2 rfl, fun a => (A.next_into_place_iff hz a s).1⟩

/-- For a *specified* finite source, even the jump vector and destination role are unique. -/
theorem next_signature_iff (s : A.FSlot) (d : Grid) (j : Role) :
    Next (A.code s.1.val) (0,s.2) (d,j) ↔ (d,j) = (A.jump s,(A.perm s).2) := by
  have ha : site s.1.val 0 ∈ A.occupied := by simp
  have H (h : site s.1.val (0 : Grid) ∈ A.occupied) : A.project s.1.val (0,s.2) h = s :=
    Prod.ext (Subtype.ext (site_zero _)) rfl
  rw [A.next_iff]
  change (∃ h : site s.1.val 0 ∈ A.occupied, (A.perm (A.project s.1.val (0,s.2) h)).2 = j ∧
    d - 0 = A.jump (A.project s.1.val (0,s.2) h)) ↔ _
  simp only [H, sub_zero, exists_prop, ha, true_and, Prod.mk.injEq]
  tauto

end FiniteArray
end Erdos104.Stationary
