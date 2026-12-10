import Submission.Defs
import Submission.RootedHub

/-! # Iterating the full two-apex augmentation

`iterHub ks t` starts at a star with `t` leaves. Each list entry is a number of
interiors, outermost operation first. **The forbidden pattern is always the full
hub**, not the clean power. `CleanFamily.clean` embeds a fixed template's clean
power in it, and `CleanFamily.groups` converts a copy in any host into `Groups`.

`Family` adds the uniform-in-the-host upper bound for each fixed positive `t`;
`Family.step` and `iterFamily` take the analytic transfer theorem as a parameter.
All structural and lower-witness results are independent of that parameter.
`hubSteps` inverts the count recurrence on reduced pairs, and `familyFor`
therefore provides the same interface directly at any `0 < a ≤ b` with `a.Coprime b`. -/

namespace Erdos571

open scoped Classical in
/-- One may supply the transfer using the direct embedding predicate from `Defs`. -/
theorem hub_upper_iff (F : Pat) (k : ℕ) (y : ℝ) : (hub F k).Upper y ↔
    ∃ C : ℝ, 0 < C ∧ ∀ (X : Type) [Fintype X] (G : SimpleGraph X),
      C * (Fintype.card X : ℝ) ^ (1+y) < G.edgeFinset.card → HubIn F k G := by
  simp only [Pat.Upper, hub_in_iff]

/-- Input expected from the upper-bound theorem; `k` is the number of interiors.
This is a parameter, not an axiom. -/
def HubTransfer : Prop := ∀ (F : Pat) (k : ℕ) (x : ℝ), Nonempty F.E → F.Aligned → F.Simple →
  0 ≤ x → x < 1 → F.Upper x → (hub F k).Upper (1 / ((k : ℝ)+2-x))

/-- The clean data does not depend on any extremal transfer result. -/
structure CleanFamily (a b : ℕ) where
  a_pos : 0 < a
  b_pos : 0 < b
  le : a ≤ b
  T : RootTemplate
  cardA : Fintype.card T.A = a
  cardB : Fintype.card T.B = b
  H : ℕ → Pat
  clean : ∀ t, 0 < t → (T.power t).LabelEmbedding (H t)
  simple : ∀ t, 0 < t → (H t).Simple
  aligned : ∀ t, 0 < t → (H t).Aligned
  edge : ∀ t, 0 < t → Nonempty (H t).E

namespace CleanFamily
variable {a b : ℕ}

/-- Number of shared roots in the lower witness; independent of `t`. -/
abbrev r (D : CleanFamily a b) := Fintype.card D.T.R

theorem groups (D : CleanFamily a b) (t : ℕ) (ht : 0 < t) {X : Type} {G : SimpleGraph X}
    (hg : (D.H t).In G) : Groups G D.r a b t := by
  simpa only [D.cardA, D.cardB] using D.T.groups_of_embedding (D.clean t ht) (D.simple t ht) hg

def seed : CleanFamily 1 1 where
  a_pos := Nat.zero_lt_one
  b_pos := Nat.zero_lt_one
  le := le_rfl
  T := starTemplate
  cardA := Fintype.card_unit
  cardB := Fintype.card_unit
  H := star
  clean t _ := star_power_embedding t
  simple t _ := star_simple t
  aligned t _ := star_aligned t
  edge := star_edge

/-- The recursion on the **full** family; the clean template advances separately. -/
def step (D : CleanFamily a b) (k : ℕ) : CleanFamily (a+k*b) ((k+1)*b+a) where
  a_pos := lt_of_lt_of_le D.a_pos (Nat.le_add_right ..)
  b_pos := lt_of_lt_of_le D.a_pos (Nat.le_add_left ..)
  le := by rw [Nat.add_mul, Nat.one_mul]; omega
  T := D.T.step k
  cardA := by rw [RootTemplate.card_step_A, D.cardA, D.cardB]
  cardB := by rw [RootTemplate.card_step_B, D.cardB, D.cardA]
  H t := hub (D.H t) k
  clean t ht := D.T.stepEmbedding (D.clean t ht) k
  simple t ht := hub_simple _ _ (D.simple t ht)
  aligned t ht := hub_aligned _ _ (D.edge t ht)
  edge t ht := hub_edge _ _ (D.edge t ht)

@[simp] theorem step_H (D : CleanFamily a b) (k t : ℕ) : (D.step k).H t = hub (D.H t) k := rfl

@[simp] theorem step_r (D : CleanFamily a b) (k : ℕ) : (D.step k).r = 2+D.r :=
  D.T.card_step_R k

theorem exp_nonneg (D : CleanFamily a b) : 0 ≤ 1 - (a : ℝ)/b := by
  apply sub_nonneg.mpr; apply (div_le_one (by exact_mod_cast D.b_pos)).mpr; exact_mod_cast D.le

theorem exp_lt_one (D : CleanFamily a b) : 1 - (a : ℝ)/b < 1 :=
  sub_lt_self 1 (div_pos (by exact_mod_cast D.a_pos) (by exact_mod_cast D.b_pos))

end CleanFamily

/-- Matching the combinatorial counts to the transfer exponent. -/
theorem hub_exponent (a b k : ℕ) (ha : 0 < a) (hb : 0 < b) :
    1 - ((a+k*b : ℕ) : ℝ) / (((k+1)*b+a : ℕ) : ℝ) = 1 / ((k : ℝ)+2-(1-(a : ℝ)/b)) := by
  push_cast
  rw [show (k : ℝ)+2-(1-(a : ℝ)/b) = (k+1) + (a : ℝ)/b by ring]
  have h₁ : ((k : ℝ)+1)*b+a ≠ 0 := by positivity
  have h₂ : (b : ℝ) ≠ 0 := by positivity
  field_simp; ring

namespace CleanFamily
variable {a b : ℕ}

theorem step_upper (D : CleanFamily a b) (k : ℕ) (transfer : HubTransfer)
    (hu : ∀ t, 0 < t → (D.H t).Upper (1-(a : ℝ)/b)) (t : ℕ) (ht : 0 < t) :
    ((D.step k).H t).Upper (1 - ((a+k*b : ℕ) : ℝ) / (((k+1)*b+a : ℕ) : ℝ)) := by
  rw [step_H, hub_exponent a b k D.a_pos D.b_pos]
  exact transfer _ k _ (D.edge t ht) (D.aligned t ht) (D.simple t ht) D.exp_nonneg D.exp_lt_one (hu t ht)

end CleanFamily

/-- Lower witness, structural properties and upper bounds with matching counts. -/
structure Family (a b : ℕ) extends CleanFamily a b where
  upper : ∀ t, 0 < t → (H t).Upper (1-(a : ℝ)/b)

namespace Family
variable {a b : ℕ}

abbrev r (D : Family a b) := D.toCleanFamily.r

theorem groups (D : Family a b) (t : ℕ) (ht : 0 < t) {X : Type} {G : SimpleGraph X}
    (hg : (D.H t).In G) : Groups G D.r a b t := D.toCleanFamily.groups t ht hg

def seed : Family 1 1 where
  toCleanFamily := CleanFamily.seed
  upper t ht := by
    simpa [CleanFamily.seed] using star_upper t ht

def step (D : Family a b) (k : ℕ) (transfer : HubTransfer) : Family (a+k*b) ((k+1)*b+a) where
  toCleanFamily := D.toCleanFamily.step k
  upper := D.toCleanFamily.step_upper k transfer D.upper

@[simp] theorem step_H (D : Family a b) (k : ℕ) (transfer : HubTransfer) (t : ℕ) :
    (D.step k transfer).H t = hub (D.H t) k := rfl

@[simp] theorem step_r (D : Family a b) (k : ℕ) (transfer : HubTransfer) :
    (D.step k transfer).r = 2+D.r := D.toCleanFamily.step_r k

end Family

/-- `(private vertices, private edges)` per group. Head of list is outermost. -/
def hubCounts : List ℕ → ℕ × ℕ
  | [] => (1,1)
  | k::ks => let p := hubCounts ks; (p.1+k*p.2, (k+1)*p.2+p.1)

def iterClean : (ks : List ℕ) → CleanFamily (hubCounts ks).1 (hubCounts ks).2
  | [] => CleanFamily.seed
  | k::ks => (iterClean ks).step k

/-- The forbidden patterns themselves need no analytic hypothesis. -/
def iterHub (ks : List ℕ) (t : ℕ) : Pat := (iterClean ks).H t

@[simp] theorem iterHub_nil (t : ℕ) : iterHub [] t = star t := rfl

@[simp] theorem iterHub_cons (k : ℕ) (ks : List ℕ) (t : ℕ) :
    iterHub (k::ks) t = hub (iterHub ks t) k := rfl

@[simp] theorem iterClean_r (ks : List ℕ) : (iterClean ks).r = 1 + 2*ks.length := by
  induction ks with
  | nil => exact Fintype.card_unit
  | cons k ks ih => rw [iterClean, CleanFamily.step_r, ih, List.length_cons]; omega

theorem iterHub_simple (ks : List ℕ) (t : ℕ) (ht : 0 < t) : (iterHub ks t).Simple :=
  (iterClean ks).simple t ht

theorem iterHub_aligned (ks : List ℕ) (t : ℕ) (ht : 0 < t) : (iterHub ks t).Aligned :=
  (iterClean ks).aligned t ht

theorem iterHub_edge (ks : List ℕ) (t : ℕ) (ht : 0 < t) : Nonempty (iterHub ks t).E :=
  (iterClean ks).edge t ht

theorem iterHub_groups (ks : List ℕ) (t : ℕ) (ht : 0 < t) {X : Type} {G : SimpleGraph X}
    (hg : (iterHub ks t).In G) : Groups G (1+2*ks.length) (hubCounts ks).1 (hubCounts ks).2 t := by
  rw [← iterClean_r]; exact (iterClean ks).groups t ht hg

theorem iterHub_upper (transfer : HubTransfer) (ks : List ℕ) (t : ℕ) (ht : 0 < t) :
    (iterHub ks t).Upper (1 - ((hubCounts ks).1 : ℝ) / (hubCounts ks).2) := by
  induction ks generalizing t with
  | nil => exact Family.seed.upper t ht
  | cons k ks ih => exact (iterClean ks).step_upper k transfer ih t ht

/-- Bundled version of the iteration, ready for a lower theorem using `Groups`. -/
def iterFamily (transfer : HubTransfer) (ks : List ℕ) : Family (hubCounts ks).1 (hubCounts ks).2 where
  toCleanFamily := iterClean ks
  upper := iterHub_upper transfer ks

@[simp] theorem iterFamily_H (transfer : HubTransfer) (ks : List ℕ) (t : ℕ) :
    (iterFamily transfer ks).H t = iterHub ks t := rfl

/-- Invert the count recurrence. With target `(a,b)` and `a < b`, the old
edge count is `d = b-a`. Divide `a-1`, not `a`, by `d` to keep the old vertex
count in `1..d` (including the zero-remainder endpoint of the Euclidean step). -/
def hubSteps (a b : ℕ) : List ℕ :=
  if h : 0 < a ∧ a < b then
    let d := b-a
    (a-1)/d :: hubSteps ((a-1)%d+1) d
  else []
termination_by b
decreasing_by omega

/-- Every positive reduced pair `a ≤ b` is realized by an explicit list of
interior counts; the terminal equal pair is exactly `(1,1)`. -/
theorem hubCounts_steps (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hc : a.Coprime b) :
    hubCounts (hubSteps a b) = (a,b) := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    rcases lt_or_eq_of_le hab with hlt | rfl
    · let d := b-a
      let k := (a-1)/d
      let c := (a-1)%d+1
      have hd : 0 < d := Nat.sub_pos_of_lt hlt
      have hc' : 0 < c := Nat.zero_lt_succ _
      have hcd : c ≤ d := Nat.succ_le_of_lt (Nat.mod_lt _ hd)
      have h₁ : c+k*d = a := by dsimp only [c,k]; have := Nat.mod_add_div' (a-1) d; omega
      have h₂ : (k+1)*d+c = b := by rw [Nat.add_mul, one_mul]; dsimp only [d] at *; omega
      have hcop : c.Coprime d := by
        apply (Nat.coprime_add_mul_right_left c d k).mp
        rw [h₁]; exact (Nat.coprime_sub_self_right hab).mpr hc
      have hsteps : hubSteps a b = k :: hubSteps c d := by rw [hubSteps, dif_pos ⟨ha,hlt⟩]
      rw [hsteps, hubCounts, ih d (by dsimp only [d]; omega) c hc' hcd hcop]
      exact Prod.ext h₁ h₂
    · have hone : a = 1 := by simpa [Nat.Coprime] using hc
      subst a; rw [hubSteps, dif_neg (by omega)]; rfl

/-- Reindex the two counts without changing the full pattern. -/
def Family.reindex {a b a' b' : ℕ} (D : Family a b) (ha : a = a') (hb : b = b') : Family a' b' :=
  ha ▸ hb ▸ D

@[simp] theorem Family.reindex_H {a b a' b' : ℕ} (D : Family a b) (ha : a = a') (hb : b = b') (t : ℕ) :
    (D.reindex ha hb).H t = D.H t := by cases ha; cases hb; rfl

/-- An actual family at prescribed reduced counts. Its graph is still the
explicit iteration of full hubs (`familyFor_H`). -/
def familyFor (transfer : HubTransfer) (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hc : a.Coprime b) : Family a b :=
  (iterFamily transfer (hubSteps a b)).reindex (congrArg Prod.fst (hubCounts_steps a b ha hab hc))
    (congrArg Prod.snd (hubCounts_steps a b ha hab hc))

@[simp] theorem familyFor_H (transfer : HubTransfer) (a b : ℕ) (ha : 0 < a) (hab : a ≤ b) (hc : a.Coprime b)
    (t : ℕ) : (familyFor transfer a b ha hab hc).H t = iterHub (hubSteps a b) t := by
  simp [familyFor]

end Erdos571
