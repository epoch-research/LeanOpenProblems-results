import Submission.E66RowLocalGate
import Submission.E66RowLocalPaid
import Submission.E66NearCaps

/-! # Sparse physical caps and tested-prime savings

These bounds are for `testedProduct` itself, i.e. the product on the intersection
with *active physical* links. In the few case the full gap is paid by the retired
prefix. In the many case the ordered prefix can pay an old-width exponential.
-/
noncomputable section
namespace E66RowLocal
open E66Calendar E66Layout E66Layout.SitePlan E66Incidence E66PhysicalGraph E66Far E66BiGate E66NearCaps
open scoped Classical

/-- The same sparse cap supplier for medium, far, and the un-erased central interval.
Only one arithmetic witness per actual ordinary site, no bound on a representation
count or any all-master-table quantifier among the inputs. -/
theorem cap_sparse {P : SitePlan} {n B : ℕ} {S : Finset ℕ} {del : Address → Address → Finset Link}
    (le : ∀ a ∈ S, a ≤ n)
    (sup : ∀ a ∈ S, ∃ U, Pair P (P.addr a) (P.addr (n-a)) (del (P.addr a) (P.addr (n-a))) U ∧
      bound P (P.era a) U ≤ B) : Cap P n S del (C_B P n S B) := by
  apply cap_of_pairs le
  intro a ha
  obtain ⟨U,pair,lim⟩ := sup a ha
  have occ : (cell P n S (P.addr a) (P.addr (n-a))).Nonempty := ⟨a,Finset.mem_filter.mpr ⟨ha,rfl,rfl⟩⟩
  exact ⟨U,pair,by simpa only [C_B,if_pos occ] using lim⟩

/-- Floors and an arbitrary positive native guard, including widths for which the
native period already exceeds the raw range. -/
theorem radix_le_wrappers_prime (P : SitePlan) (w : ℕ) :
    2^w ≤ wrappers P w * P.prime w := by
  let p := P.guard w * P.prime w
  have hp : 0 < p := Nat.mul_pos (P.guard_pos w) (P.isPrime w).pos
  have h : 2^w < (2^w/p+1)*p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  simpa only [wrappers,repeats,Nat.mul_assoc,Nat.add_comm 1,p] using h.le

/-- Multiplicative bit account with no losses except the actual native wrappers on
`F`. Off-layout links and inactive deletions cannot create a prime saving. -/
theorem pow_sum_le_tested {P : SitePlan} {s : ℕ} {F D : Finset Link} (paid : F ⊆ D ∩ P.activeLinks s) :
    (2:ℝ)^(∑ l ∈ F, l.bits) ≤ (∏ l ∈ F, (wrappers P l.bits : ℝ))*testedProduct P s D := by
  have primes : (∏ l ∈ F, (P.prime l.bits : ℝ)) ≤ testedProduct P s D :=
    Finset.prod_le_prod_of_subset_of_one_le paid (fun _ _ => Nat.cast_nonneg _) (fun l _ _ => by exact_mod_cast (P.isPrime l.bits).one_le)
  calc
    _ = ∏ l ∈ F, (2:ℝ)^l.bits := (Finset.prod_pow_eq_pow_sum ..).symm
    _ ≤ ∏ l ∈ F, ((wrappers P l.bits : ℝ)*P.prime l.bits) := Finset.prod_le_prod (fun _ _ => by positivity)
      (fun l _ => by exact_mod_cast radix_le_wrappers_prime P l.bits)
    _ = _ := Finset.prod_mul_distrib
    _ ≤ _ := mul_le_mul_of_nonneg_left primes (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))

private theorem tested_nonneg (P : SitePlan) (s : ℕ) (D : Finset Link) : 0 ≤ testedProduct P s D :=
  Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)

/-- Exact f113 inequality on the model plan or original plan. `loss` is purely a
native wrapper budget on the explicitly selected links; it is not a price or count check. -/
theorem tested_gap {P : SitePlan} {s t : ℕ} {F D : Finset Link} {J : ℝ} (hJ : 0 < J)
    (paid : F ⊆ D ∩ P.activeLinks s) (bits : (P.layout t).half ≤ (P.layout s).half + ∑ l ∈ F, l.bits)
    (loss : (∏ l ∈ F, (wrappers P l.bits : ℝ)) ≤ J) :
    rootQ P t / (J * rootQ P s) ≤ testedProduct P s D := by
  change (2:ℝ)^(P.layout t).half / (J*2^(P.layout s).half) ≤ _
  apply (div_le_iff₀ (mul_pos hJ (by positivity))).mpr
  calc
    _ ≤ (2:ℝ)^((P.layout s).half+∑ l ∈ F, l.bits) := pow_le_pow_right₀ (by norm_num) bits
    _ = (2:ℝ)^(P.layout s).half*2^(∑ l ∈ F, l.bits) := pow_add ..
    _ ≤ (2:ℝ)^(P.layout s).half*(J*testedProduct P s D) := mul_le_mul_of_nonneg_left
      ((pow_sum_le_tested paid).trans (mul_le_mul_of_nonneg_right loss (tested_nonneg ..))) (by positivity)
    _ = _ := by ring

/-- A uniform physical bound only on the selected suffix-free set. -/
theorem prod_wrappers_le {P : SitePlan} {F : Finset Link} {r U : ℕ} (pos : 0 < U)
    (hcard : F.card ≤ r) (wrap : ∀ l ∈ F, wrappers P l.bits ≤ U) :
    (∏ l ∈ F, (wrappers P l.bits : ℝ)) ≤ (U:ℝ)^r := by
  calc
    _ ≤ ∏ _l ∈ F, (U:ℝ) := Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun l hl => by exact_mod_cast wrap l hl)
    _ = _ := Finset.prod_const _
    _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast pos : (1:ℝ) ≤ U) hcard

/-- Whole physical gap when the new half does not exceed the old top. -/
theorem tested_promoted {P : SitePlan} (C : Shape) {s t : ℕ} {D : Finset Link} {J : ℝ}
    (hs : P.layout s = C.layout s) (ht : P.layout t = C.layout t) (ord : s ≤ t)
    (clip : (P.layout t).half ≤ 2*(P.layout s).half) (hJ : 0 < J)
    (paid : promoted (P.layout s) (P.layout t) ⊆ D ∩ P.activeLinks s)
    (loss : (∏ l ∈ promoted (P.layout s) (P.layout t), (wrappers P l.bits : ℝ)) ≤ J) :
    rootQ P t / (J * rootQ P s) ≤ testedProduct P s D := by
  apply tested_gap hJ paid _ loss
  rw [hs,ht] at clip ⊢
  exact ordered_promoted_bits C ord clip

/-- Concrete medium case. Complementary to `Early`: mark the first `r` active, delete
all FULLY promoted old y-tests. No external sum-of-bits or J-loss witness required. -/
theorem tested_not_early {P : SitePlan} (C : Shape) {s t r U : ℕ} {D : Finset Link}
    (hs : P.layout s = C.layout s) (ht : P.layout t = C.layout t) (ord : s ≤ t)
    (few : ¬Early (P.layout s) (P.layout t) r) (active : firstLinks (P.layout s) r ⊆ P.active s)
    (erased : promoted (P.layout s) (P.layout t) ⊆ D) (pos : 0 < U)
    (wrap : ∀ l ∈ (P.layout s).links, wrappers P l.bits ≤ U) :
    rootQ P t / ((U:ℝ)^r * rootQ P s) ≤ testedProduct P s D := by
  have reg : (P.layout s).Regular := hs ▸ C.layout_regular s
  obtain ⟨clip,sub⟩ := not_early reg few
  refine tested_promoted C hs ht ord clip.le (pow_pos (Nat.cast_pos.mpr pos) _) ?_ ?_
  · intro l hl
    exact Finset.mem_inter.mpr ⟨erased hl,Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hl).1,active (sub hl)⟩⟩
  · apply prod_wrappers_le pos _ (fun l hl => wrap l (Finset.mem_filter.mp hl).1)
    exact (Finset.card_le_card sub).trans ((card_firstLinks reg r) ▸ min_le_left ..)

/-- Also handles a numerical few cut, including equality. When `Early` happens to
hold, the `r` monitors themselves are fully promoted and pay by the numerical
comparison; otherwise the previous theorem uses just the fully promoted subset. -/
theorem tested_small_gap {P : SitePlan} (C : Shape) {s t r U : ℕ} {D : Finset Link}
    (hs : P.layout s = C.layout s) (ht : P.layout t = C.layout t) (ord : s ≤ t)
    (few : (P.layout t).half ≤ (P.layout s).half + ∑ l ∈ firstLinks (P.layout s) r, l.bits)
    (active : firstLinks (P.layout s) r ⊆ P.active s) (erased : promoted (P.layout s) (P.layout t) ⊆ D)
    (pos : 0 < U) (wrap : ∀ l ∈ (P.layout s).links, wrappers P l.bits ≤ U) :
    rootQ P t / ((U:ℝ)^r * rootQ P s) ≤ testedProduct P s D := by
  by_cases h : Early (P.layout s) (P.layout t) r
  · refine tested_gap (pow_pos (Nat.cast_pos.mpr pos) _) ?_ few ?_
    · intro l hl
      have phys := (Finset.mem_filter.mp hl).1
      exact Finset.mem_inter.mpr ⟨erased (Finset.mem_filter.mpr ⟨phys,h l hl⟩),Finset.mem_inter.mpr ⟨phys,active hl⟩⟩
    · apply prod_wrappers_le (F := firstLinks (P.layout s) r) pos _ (fun l hl => wrap l (Finset.mem_filter.mp hl).1)
      rw [card_firstLinks (hs ▸ C.layout_regular s)]; exact min_le_left ..
  · exact tested_not_early C hs ht ord h active erased pos wrap

/-- The f87 `wraps` and the physical incidence budget are exactly the same native
quantity, not two independent loss parameters. -/
theorem wraps_eq (P : SitePlan) (l : Link) :
    wraps l.xs.radix (P.guard l.bits) (P.prime l.bits) = wrappers P l.bits := by
  unfold wraps wrappers repeats; ac_rfl

/-- Lower bound from an actual monitored active prefix of physical tests. `prime` is
needed only on those native fields. In particular a threshold `gain` need not be a
multiple of this old round's width. -/
theorem tested_first_gain {P : SitePlan} {s r b gain : ℕ} {D : Finset Link}
    (reg : (P.layout s).Regular) (nr : r ≤ (P.layout s).links.card)
    (active : firstLinks (P.layout s) r ⊆ P.active s) (erased : firstLinks (P.layout s) r ⊆ D)
    (prime : ∀ l ∈ firstLinks (P.layout s) r, 2^b ≤ P.prime l.bits)
    (enough : gain ≤ b*r) : (2:ℝ)^gain ≤ testedProduct P s D := by
  let F := firstLinks (P.layout s) r
  have paid : F ⊆ D ∩ P.activeLinks s := fun _ hl => Finset.mem_inter.mpr
    ⟨erased hl,Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hl).1,active hl⟩⟩
  calc
    _ ≤ (2:ℝ)^(b*r) := pow_le_pow_right₀ (by norm_num) enough
    _ = ∏ _l ∈ F, (2:ℝ)^b := by rw [Finset.prod_const,← pow_mul,card_firstLinks reg r,min_eq_left nr]
    _ ≤ ∏ l ∈ F, (P.prime l.bits : ℝ) := Finset.prod_le_prod (fun _ _ => by positivity) (fun l hl => by exact_mod_cast prime l hl)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le paid (fun _ _ => Nat.cast_nonneg _) (fun l _ _ => by exact_mod_cast (P.isPrime l.bits).one_le)

/-- Far saving using the same wrapper bound as for the local grid (no separate
lower bound for each prime). This tests a scalar budget, not a solution count. -/
theorem tested_first_wrapped_gain {P : SitePlan} {s r w gain U : ℕ} {D : Finset Link}
    (reg : (P.layout s).Regular) (nr : r ≤ (P.layout s).links.card) (pos : 0 < U)
    (active : firstLinks (P.layout s) r ⊆ P.active s) (erased : firstLinks (P.layout s) r ⊆ D)
    (width : ∀ l ∈ firstLinks (P.layout s) r, w ≤ l.bits)
    (wrap : ∀ l ∈ firstLinks (P.layout s) r, wrappers P l.bits ≤ U)
    (budget : (U:ℝ)^r * (2:ℝ)^gain ≤ (2:ℝ)^(w*r)) : (2:ℝ)^gain ≤ testedProduct P s D := by
  let F := firstLinks (P.layout s) r
  have paid : F ⊆ D ∩ P.activeLinks s := fun _ hl => Finset.mem_inter.mpr
    ⟨erased hl,Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hl).1,active hl⟩⟩
  have card : F.card = r := (card_firstLinks reg r).trans (min_eq_left nr)
  have bits : w*r ≤ ∑ l ∈ F, l.bits := calc
    _ = ∑ _l ∈ F, w := by simp only [Finset.sum_const,nsmul_eq_mul,card]; exact Nat.mul_comm _ _
    _ ≤ _ := Finset.sum_le_sum width
  apply le_of_mul_le_mul_left (a := (U:ℝ)^r) _ (pow_pos (Nat.cast_pos.mpr pos) _)
  exact budget.trans ((pow_le_pow_right₀ (by norm_num) bits).trans ((pow_sum_le_tested paid).trans
    (mul_le_mul_of_nonneg_right (prod_wrappers_le pos card.le wrap) (tested_nonneg ..))))

/-- Direct `2^(6*w)` bound for f15 far cells. Twelve active erased prefix links suffice
when the common wrapper squared fits under the smallest raw radix. No log or rounding. -/
theorem tested_six {P : SitePlan} {s w U : ℕ} {D : Finset Link}
    (reg : (P.layout s).Regular) (nr : 12 ≤ (P.layout s).links.card) (pos : 0 < U)
    (active : firstLinks (P.layout s) 12 ⊆ P.active s) (erased : firstLinks (P.layout s) 12 ⊆ D)
    (width : ∀ l ∈ firstLinks (P.layout s) 12, w ≤ l.bits)
    (wrap : ∀ l ∈ firstLinks (P.layout s) 12, wrappers P l.bits ≤ U) (budget : U^2 ≤ 2^w) :
    (2:ℝ)^(6*w) ≤ testedProduct P s D := by
  apply tested_first_wrapped_gain reg nr pos active erased width wrap
  have cost : (U:ℝ)^2 ≤ (2:ℝ)^w := by exact_mod_cast budget
  calc
    _ = ((U:ℝ)^2)^6 * ((2:ℝ)^w)^6 := by rw [← pow_mul,← pow_mul,Nat.mul_comm 6 w]
    _ ≤ (((2:ℝ)^w)^6)*((2:ℝ)^w)^6 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) cost _) (by positivity)
    _ = (2:ℝ)^(w*12) := by rw [← pow_add,← pow_mul]

end E66RowLocal
