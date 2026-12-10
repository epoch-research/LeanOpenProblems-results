import Submission.Proof.SeedAmplifyTable

/-! Paying a real three-pair gate, bulk completion, and the induced subtable
which deletes vertices (not merely marks). These do not require packing. -/
namespace SeedAmplify
noncomputable section
open Finset MesoPack
open scoped Classical

def available (T : Table) (p : ℂ) (K : Finset ℂ) := (star T p).filter (fun h => opp T.w p h ⊆ K)

theorem available_loss (T : Table) (p : ℂ) (K : Finset ℂ) :
    (star T p).card ≤ (available T p K).card + 2*(T.pins \ K).card := by
  let bad := (star T p).filter (fun h => ¬ opp T.w p h ⊆ K)
  have hs : bad ⊆ (star T p).filter (fun h => ¬Disjoint (opp T.w p h) (T.pins \ K)) := by
    intro h hh; obtain ⟨hz,hn⟩ := mem_filter.mp hh
    obtain ⟨q,hq,hk⟩ := not_subset.mp hn
    exact mem_filter.mpr ⟨hz,not_disjoint_iff.mpr ⟨q,hq,mem_sdiff.mpr ⟨opp_pin hz hq,hk⟩⟩⟩
  have hb := (card_le_card hs).trans (blocked (star T p) (T.pins \ K) Subset.rfl)
  have eq : (available T p K).card + bad.card = (star T p).card := card_filter_add_card_filter_not _
  omega

def Paid (G : Menu) (T : Table) (S : Finset ℂ) (l : ℕ) (p h : ℂ) :=
  Built G T S l (ends T.w p h).1 ∧ Built G T S l (ends T.w p h).2

theorem pay {T : Table} {G : Menu} {S : Finset ℂ} {l : ℕ} {p h i j : ℂ}
    (hh : h ∈ star T p) (hi : i ∈ star T p) (hj : j ∈ star T p) (ha : Apart T.w p h i)
    (hg : Third G T.w p h i j) (A : Paid G T S l p h) (B : Paid G T S l p i) (C : Paid G T S l p j) :
    Built G T S (l+1) p := by
  apply Built.gate hh hi hj ha hg
  intro x; fin_cases x <;> first | exact A.1 | exact A.2 | exact B.1 | exact B.2 | exact C.1 | exact C.2

/-- After the bulk round, choose two disjoint wholly paid marks and use
readiness *at that pair* to choose a paid third. -/
theorem complete {G : Menu} {T : Table} {S K : Finset ℂ} {l : ℕ} {d : ℝ}
    (D : Dense T d) (scale : 16 ≤ d*T.pins.card) (miss : ((T.pins \ K).card : ℝ) ≤ d*T.pins.card/8)
    (known : ∀ y ∈ K, Built G T S l y) (p : ℂ) (hp : p ∈ good G T d) : Built G T S (l+1) p := by
  let A := available T p K
  obtain ⟨hp',ready⟩ := mem_filter.mp hp
  have z : ((star T p).card : ℝ) ≤ A.card + 2*((T.pins \ K).card : ℝ) := by exact_mod_cast available_loss T p K
  have large : d*T.pins.card/8 < (A.card : ℝ) := by linarith only [D p hp',z,scale,miss]
  have four : 4 < A.card := by exact_mod_cast (by linarith only [D p hp',z,scale,miss] : (4:ℝ) < A.card)
  have sub : A ⊆ star T p := filter_subset ..
  obtain ⟨h,hh⟩ := card_pos.mp (by omega : 0 < A.card)
  have small := blocked A (opp T.w p h) sub
  have card : (opp T.w p h).card ≤ 2 := by rw [(ends_spec (sub hh)).2]; exact (card_insert_le ..).trans (by simp)
  obtain ⟨i,hi,hd⟩ : ∃ i ∈ A, Apart T.w p h i := by
    by_contra! no
    have eq : A.filter (fun i => ¬Disjoint (opp T.w p i) (opp T.w p h)) = A :=
      filter_eq_self.mpr fun i hi d => no i hi d.symm
    rw [eq] at small; omega
  obtain ⟨j,hj,hg⟩ : ∃ j ∈ A, Third G T.w p h i j := by
    by_contra! no
    have hs : A ⊆ (star T p).filter (fun j => ¬Third G T.w p h i j) := fun j hj => mem_filter.mpr ⟨sub hj,no j hj⟩
    exact (not_le_of_gt large) ((Nat.cast_le.mpr (card_le_card hs)).trans (ready h (sub hh) i (sub hi) hd))
  have paid (x : ℂ) (hx : x ∈ A) : Paid G T S l p x :=
    ⟨known _ ((mem_filter.mp hx).2 (mem_ends (sub hx)).1),known _ ((mem_filter.mp hx).2 (mem_ends (sub hx)).2)⟩
  exact pay (sub hh) (sub hi) (sub hj) hd hg (paid h hh) (paid i hi) (paid j hj)

/-- Keep precisely V and those marks whose three assigned witnesses survive. -/
def cut (T : Table) (V : Finset ℂ) : Table where
  pins := V
  sites := T.sites.filter (fun h => T.key h ⊆ V)
  w := T.w
  pin_mem _h hh i := (mem_filter.mp hh).2 (mem_image_of_mem _ (mem_univ i))
  distinct h hh := T.distinct h (mem_filter.mp hh).1
  incident h hh := T.incident h (mem_filter.mp hh).1

theorem cut_sub {T : Table} {V : Finset ℂ} (h : V ⊆ T.pins) : Sub (cut T V) T := ⟨h,filter_subset ..,rfl⟩

theorem cut_degree (T : Table) (V : Finset ℂ) (p : ℂ) (hp : p ∈ V) :
    (star T p).card ≤ (star (cut T V) p).card + 2*(T.pins \ V).card := by
  have hs : available T p V ⊆ star (cut T V) p := by
    intro h hh; obtain ⟨hm,ha⟩ := mem_filter.mp hh; obtain ⟨hz,hp'⟩ := mem_filter.mp hm
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hz,?_⟩,hp'⟩
    intro y hy; by_cases e : y = p
    · exact e ▸ hp
    · exact ha (mem_erase.mpr ⟨e,hy⟩)
  exact (available_loss T p V).trans (Nat.add_le_add_right (card_le_card hs) _)

end
end SeedAmplify
