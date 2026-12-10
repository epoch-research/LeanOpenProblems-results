import Submission.Proof.SeedAmplifyProgram
import Submission.Proof.MesoPack

/-! Marked stars, physical opposite pairs, and the sole frame-local input. -/
namespace SeedAmplify
noncomputable section
open Finset MesoPack
open scoped Classical

abbrev Wires := ℂ → Fin 3 → ℂ

def star (T : Table) (p : ℂ) := T.sites.filter (p ∈ T.key ·)
def Dense (T : Table) (d : ℝ) := ∀ p ∈ T.pins, d*T.pins.card ≤ ((star T p).card : ℝ)

def opp (w : Wires) (p h : ℂ) := (univ.image (w h)).erase p

def ends (w : Wires) (p h : ℂ) : ℂ × ℂ :=
  if e : ∃ z : ℂ × ℂ, z.1 ≠ z.2 ∧ opp w p h = {z.1,z.2} then e.choose else (0,0)

theorem ends_spec {T : Table} {p h : ℂ} (hh : h ∈ star T p) :
    (ends T.w p h).1 ≠ (ends T.w p h).2 ∧ opp T.w p h = {(ends T.w p h).1,(ends T.w p h).2} := by
  have e := mem_filter.mp hh
  have hc : (opp T.w p h).card = 2 := by
    change ((T.key h).erase p).card = 2
    rw [card_erase_of_mem e.2,T.key_card e.1]
  obtain ⟨x,y,hxy,h⟩ := card_eq_two.mp hc
  have ex : ∃ z : ℂ × ℂ, z.1 ≠ z.2 ∧ opp T.w p _ = {z.1,z.2} := ⟨(x,y),hxy,h⟩
  simpa only [ends,dif_pos ex] using ex.choose_spec

theorem opp_pin {T : Table} {p h y : ℂ} (hh : h ∈ star T p) (hy : y ∈ opp T.w p h) : y ∈ T.pins :=
  T.key_mem (mem_filter.mp hh).1 (mem_erase.mp hy).2

theorem mem_ends {T : Table} {p h : ℂ} (hh : h ∈ star T p) :
    (ends T.w p h).1 ∈ opp T.w p h ∧ (ends T.w p h).2 ∈ opp T.w p h := by
  rw [(ends_spec hh).2]; simp

/-- Sites touching even one forbidden partner. The pivot itself is never a partner. -/
theorem blocked {T : Table} {p : ℂ} (L Z : Finset ℂ) (hL : L ⊆ star T p) :
    (L.filter (fun h => ¬ Disjoint (opp T.w p h) Z)).card ≤ 2*Z.card := by
  let r := fun h y => y ∈ opp T.w p h
  let A := L.filter (fun h => ¬ Disjoint (opp T.w p h) Z)
  have lo (h : ℂ) (hh : h ∈ A) : 1 ≤ (Z.bipartiteAbove r h).card := by
    obtain ⟨y,hy,hz⟩ := not_disjoint_iff.mp (mem_filter.mp hh).2
    exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hz,hy⟩⟩
  have hi (y : ℂ) (_ : y ∈ Z) : (A.bipartiteBelow r y).card ≤ 2 := by
    by_cases e : p = y
    · subst y; simp [bipartiteBelow,r,opp]
    apply (card_le_card (t := T.sites.filter (fun h => p ∈ T.key h ∧ y ∈ T.key h)) ?_).trans (T.sparse.pair p y e)
    intro h hh; obtain ⟨ha,hy⟩ := mem_filter.mp hh
    obtain ⟨hs,hp⟩ := mem_filter.mp (hL (mem_filter.mp ha).1)
    exact mem_filter.mpr ⟨hs,hp,(mem_erase.mp hy).2⟩
  simpa [mul_comm] using card_mul_le_card_mul r lo hi

abbrev Apart (w : Wires) (p h i : ℂ) := Disjoint (opp w p h) (opp w p i)

def inputs (w : Wires) (p h i j : ℂ) : Fin 6 → ℂ :=
  ![(ends w p h).1,(ends w p h).2,(ends w p i).1,(ends w p i).2,(ends w p j).1,(ends w p j).2]

/-- Real proper-completion relation with three different centers, on the six
ordered input points alone. Here ℂ is the ordinary Euclidean plane. -/
def Completes (v : Fin 6 → ℂ) (p : ℂ) := ∃ c : Fin 3 → ℂ, Function.Injective c ∧ ∀ i,
  let a := v ⟨2*i.val,by omega⟩
  let b := v ⟨2*i.val+1,by omega⟩
  p ≠ a ∧ p ≠ b ∧ a ≠ b ∧ dist (c i) p = 1 ∧ dist (c i) a = 1 ∧ dist (c i) b = 1

/-- Three such actual marks always give at least the physical completion, even
before imposing singleton identification. -/
theorem actual_completion {T : Table} {p h i j : ℂ} (hh : h ∈ star T p) (hi : i ∈ star T p)
    (hj : j ∈ star T p) (a : Apart T.w p h i) (b : Apart T.w p h j) (c : Apart T.w p i j) :
    Completes (inputs T.w p h i j) p := by
  have different {x y : ℂ} (hx : x ∈ star T p) (d : Apart T.w p x y) : x ≠ y := by
    rintro rfl; exact disjoint_left.mp d (mem_ends hx).1 (mem_ends hx).1
  have ha := different hh a
  have hb := different hh b
  have hc := different hi c
  have works {x : ℂ} (hx : x ∈ star T p) :
      p ≠ (ends T.w p x).1 ∧ p ≠ (ends T.w p x).2 ∧ (ends T.w p x).1 ≠ (ends T.w p x).2 ∧
      dist x p = 1 ∧ dist x (ends T.w p x).1 = 1 ∧ dist x (ends T.w p x).2 = 1 := by
    obtain ⟨e,f⟩ := mem_ends hx
    obtain ⟨h1,e'⟩ := mem_erase.mp e; obtain ⟨h2,f'⟩ := mem_erase.mp f
    obtain ⟨hs,hp⟩ := mem_filter.mp hx
    exact ⟨h1.symm,h2.symm,(ends_spec hx).1,T.dist_of_key hs hp,T.dist_of_key hs e',T.dist_of_key hs f'⟩
  refine ⟨![h,i,j],?_,?_⟩
  · intro x y eq; fin_cases x <;> fin_cases y <;> first | rfl | exact (ha eq).elim | exact (ha eq.symm).elim | exact (hb eq).elim | exact (hb eq.symm).elim | exact (hc eq).elim | exact (hc eq.symm).elim
  · intro x; fin_cases x <;> first | exact works hh | exact works hi | exact works hj

def Identifies (w : Wires) (p h i j : ℂ) := Apart w p h j ∧ Apart w p i j ∧
  ∀ q, Completes (inputs w p h i j) q ↔ q = p

def Third (G : Menu) (w : Wires) (p h i j : ℂ) :=
  Identifies w p h i j ∧ ∃ g ∈ G, Maps g (inputs w p h i j) p

/-- Any two disjoint *actual* pairs. Count the forbidden third marks at the
same physical pivot. The count includes pairs reusing partners. -/
def Ready (G : Menu) (T : Table) (u : ℝ) (p : ℂ) : Prop :=
  ∀ h ∈ star T p, ∀ i ∈ star T p, Apart T.w p h i →
    (((star T p).filter (fun j => ¬ Third G T.w p h i j)).card : ℝ) ≤ u

def good (G : Menu) (T : Table) (d : ℝ) := T.pins.filter (Ready G T (d*T.pins.card/8))

/-- Clean-gate consequence of the static mate estimate and rational chart theorem.
At every fixed positive density the exceptional fraction tends uniformly to zero.
Quantification over actual tables permits reapplication at each child's own scale. -/
def FewBad (G : Menu) : Prop := ∀ d > (0:ℝ), ∀ ε > (0:ℝ), ∃ N : ℕ, ∀ T : Table,
  N ≤ T.pins.card → Dense T d → ((T.pins \ good G T d).card : ℝ) ≤ ε*T.pins.card

/-- Certificates only use actual marked sites of the indicated table. -/
inductive Built (G : Menu) (T : Table) (S : Finset ℂ) : ℕ → ℂ → Prop where
  | seed {l p} : p ∈ S → Built G T S l p
  | gate {l p h i j} : h ∈ star T p → i ∈ star T p → j ∈ star T p → Apart T.w p h i →
      Third G T.w p h i j → (∀ a, Built G T S l (inputs T.w p h i j a)) → Built G T S (l+1) p

structure Sub (U T : Table) : Prop where
  pins : U.pins ⊆ T.pins
  sites : U.sites ⊆ T.sites
  wires : U.w = T.w

theorem Sub.star {U T : Table} (s : Sub U T) (p : ℂ) : star U p ⊆ star T p := by
  intro h hh; obtain ⟨hs,hp⟩ := mem_filter.mp hh
  exact mem_filter.mpr ⟨s.sites hs,by simpa [Table.key,← s.wires] using hp⟩

theorem Sub.ready {G : Menu} {U T : Table} {u v : ℝ} {p : ℂ} (s : Sub U T)
    (h : Ready G T u p) (hu : u ≤ v) : Ready G U v p := by
  intro i hi j hj ha
  rw [s.wires] at ha ⊢
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (s.star p)))).trans
    ((h i (s.star p hi) j (s.star p hj) ha).trans hu)

theorem Built.lift {G : Menu} {U T : Table} {S R : Finset ℂ} {l : ℕ} {p : ℂ}
    (h : Built G U S l p) (s : Sub U T) (hs : S ⊆ R) : Built G T R l p := by
  induction h with
  | seed hp => exact .seed (hs hp)
  | gate ha hb hc hd hg _ ih =>
    rw [s.wires] at hd hg ih
    exact .gate (s.star _ ha) (s.star _ hb) (s.star _ hc) hd hg ih

theorem Built.later {G : Menu} {T : Table} {S : Finset ℂ} {l : ℕ} {p : ℂ}
    (h : Built G T S l p) : Built G T S (l+1) p := by
  induction h with
  | seed hp => exact .seed hp
  | gate a b c d e _ ih => exact .gate a b c d e ih

/-- Compile a marked-site proof tree into scalar rational syntax with actual
seed-coordinate variables. Size bounds leaf occurrences, not just distinct variables. -/
theorem Built.compile {G : Menu} {T : Table} {S : Finset ℂ} {l : ℕ} {p : ℂ}
    (h : Built G T S l p) (c : Bool) : ∃ e : Expr (S × Bool), e.size ≤ format G ^ l ∧
    e.Defined (fun i => xy i.1.val i.2) ∧ e.value (fun i => xy i.1.val i.2) = xy p c := by
  have base : 1 ≤ format G := Nat.le_add_right ..
  induction h generalizing c with
  | @seed l z hz => exact ⟨.var (⟨z,hz⟩,c),one_le_pow₀ base, trivial,rfl⟩
  | @gate l z h i j _ _ _ _ ht _ ih =>
    obtain ⟨g,hg,hm⟩ := ht.2
    choose f hsize hdef hval using ih
    let v := fun ab : Fin 6 × Bool => f ab.1 ab.2
    have eq : (fun ab => (v ab).value (fun t => xy t.1.val t.2)) = fun ab => xy (inputs T.w z h i j ab.1) ab.2 :=
      funext (fun ab => hval ab.1 ab.2)
    refine ⟨(g c).subst v,?_,?_,?_⟩
    · rw [pow_succ']
      exact ((g c).size_subst v (one_le_pow₀ base) (fun ab => hsize ab.1 ab.2)).trans
        (Nat.mul_le_mul_right _ (size_chart hg c))
    · apply Expr.defined_subst (g c) v _ (fun ab => hdef ab.1 ab.2); rw [eq]; exact (hm c).1
    · rw [Expr.value_subst,eq]; exact (hm c).2

end
end SeedAmplify
